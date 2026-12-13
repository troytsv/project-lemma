"""Rebuild the entire 021 closure from source with one Lean worker, then audit it."""
import argparse
from contextlib import chdir
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
SCRIPTS = HERE.parents[2] / 'tools/skills/project-lemma-publication/scripts'
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(PROBLEM / 'checks'))
from referee import audit_modules, check_contract_file, module_sources, source_has_sorry
from referee_statements import check_statement
from lift_controls import module as lift_mutations

LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
LOCAL = Path('Mathlib/RingTheory/ZMod/LocalRing.lean')
LOCAL_IMPORTS = {'Mathlib.Algebra.Field.ZMod', 'Mathlib.RingTheory.LocalRing.RingHom.Basic'}
FLAGS = ['-j1', '-M4000', '-DwarningAsError=true']
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|extern|implemented_by|run_tac|run_cmd|skipKernelTC)\b')
IDS = ('all', 'positive', 'triangular', 'square', 'sharp', 'five-lift',
       'local-five', 'triangular-five', 'square-five')
LITERAL_IDS = ('spectrum-physical', 'spectrum-shift-lengths', 'spectrum-tower',
               'spectrum-prime-at-conditional', 'spectrum-power-at-conditional',
               'spectrum-criterion', 'spectrum-solutions', 'five-comparisons-sharp')
LITERAL_MUTATION_COUNTS = (2, 2, 2, 1, 1, 1, 1, 2)


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def source_plan():
    sheet, roots, claims = check_statement(PROBLEM)
    require(tuple(c['id'] for c in claims) == IDS + LITERAL_IDS, 'Incomplete inventory')
    sources = module_sources(PROBLEM)
    inventory = json.loads((HERE / 'proof-inputs.json').read_bytes())
    actual = {name: digest(file) for name, file in sources.items()}
    require(actual == inventory['modules'], 'Lean input hashes differ')
    for key, value in inventory['files'].items():
        require(digest(PROBLEM / key) == value, f'Changed file {key}')
    require((HERE / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0',
            'Toolchain must be Lean 4.36.0')
    manifest = json.loads((HERE / 'lake-manifest.json').read_bytes())['packages']
    pins = {d['name']: d['rev'] for d in manifest}
    require(len(manifest) == len(pins) == 9 and
            pins['mathlib'] == 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842', 'Invalid package pins')
    graph, used, external = TopologicalSorter(), set(), set(LOCAL_IMPORTS)

    def visit(name):
        if name in used:
            return
        used.add(name)
        text = sources[name].read_text(encoding='utf8')
        require(not source_has_sorry(text) and not FORBIDDEN.search(text), f'Unsupported source {name}')
        local = []
        for line in text.splitlines():
            if not re.match(r'^\s*(?:public\s+)?import\b', line):
                continue
            match = re.fullmatch(r'import ([A-Za-z0-9_.]+)', line)
            require(match, f'Unrecognized import {line}')
            dep = match[1]
            if dep.startswith('Mathlib.'):
                external.add(dep)
            elif dep != 'LocalRing':
                require(dep in sources, f'Unknown local import {dep}')
                local.append(dep)
                visit(dep)
        if name == 'Expected':
            require(not local and 'import LocalRing' not in text, 'Proof import in specification')
        graph.add(name, *local)

    for name in roots:
        visit(name)
    require(used == sources.keys(), f'Unexpected module set {used ^ sources.keys()}')
    require(not FORBIDDEN.search(sheet.read_text(encoding='utf8')), 'Unsupported statement source')
    changes(claims[:len(IDS)])
    literal_changes(claims)
    require(len(lift_mutations()[1]) == 25, 'Incomplete lift controls')
    return sources, list(graph.static_order()), sorted(external), pins, roots, claims


def changes(claims):
    table = {
        'all': ('0 < t', '0 ≤ t'), 'positive': ('0 < D', '1 < D'),
        'triangular': ('S 1', 'S 2'), 'square': ('D 2', 'D 1'),
        'sharp': ('Independent.D t N c ≤ e', 'Independent.D t N c < e'),
        'local-five': ('i ≤ 5', 'i ≤ 4'), 'triangular-five': ('n ≤ 5', 'n ≤ 4'),
        'square-five': ('p ^ a = 5', 'p ^ a = 25')}
    source = (HERE / 'Expected.lean').read_text(encoding='utf8')
    out = []
    for claim in claims:
        if claim['id'] == 'five-lift':
            continue
        prop = claim['type']
        if prop.startswith('Independent.'):
            name = prop.split('.')[1]
            prop = source.split('def '+name+' : Prop :=', 1)[1].split('\n\n', 1)[0].strip()
            prop = 'open Independent in\n' + prop
        old, new = table[claim['id']]
        require(prop.count(old) == 1, f'Control anchor missing for {old}')
        out.append(dict(claim, type=prop.replace(old, new)))
    require(len(out) == 8, 'Missing negative types')
    return out


def literal_changes(claims):
    by_id = {claim['id']: claim for claim in claims}
    mutations = json.loads((HERE / 'spectrum-mutations.json').read_bytes())
    require(isinstance(mutations, dict) and tuple(mutations) == LITERAL_IDS,
            'Incomplete literal controls')
    for claim_id, count in zip(LITERAL_IDS, LITERAL_MUTATION_COUNTS, strict=True):
        types = mutations[claim_id]
        require(isinstance(types, list) and len(types) == count and
                all(isinstance(prop, str) and prop.strip() and
                    len(prop.splitlines()) == 1 for prop in types) and
                len(set(types)) == count, f'Invalid controls for {claim_id}')
        require(all('open Finset in\n' + prop != by_id[claim_id]['type'] for prop in types),
                f'Unchanged control for {claim_id}')
    return [(by_id[claim_id]['theorem'], prop)
            for claim_id, types in mutations.items() for prop in types]


def dependencies(args, external, pins):
    exe = args.lean or shutil.which('lean')
    require(exe, 'Lean executable missing')
    env = {k: v for k, v in os.environ.items()
           if k not in {'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN'}}
    env.update(LEAN_NUM_THREADS='1', PYTHONUTF8='1')

    def query(cmd):
        return subprocess.check_output(cmd, cwd=HERE, env=env, text=True).strip()

    prefix = Path(query([exe, '--print-prefix']))
    lean = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = query([lean, '--version'])
    require('version 4.36.0,' in version and query([lean, '--githash']) == LEAN_COMMIT, version)
    print(version, 'sha256', digest(lean), flush=True)
    libs = []
    packages = args.packages.resolve()
    for name, rev in pins.items():
        package = packages / name
        require(query(['git', '--no-optional-locks', '-C', package, 'rev-parse', 'HEAD']) == rev,
                f'Changed package {name}')
        lib = package / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
        print('Dependency', name, rev)
    for item in external:
        obj = Path(*item.split('.')).with_suffix('.olean')
        require(any((Path(lib) / obj).is_file() for lib in libs), f'Missing {item}')
    local = packages / 'mathlib' / LOCAL
    body = local.read_bytes().replace(b'\r\n', b'\n')
    require(sha256(body).hexdigest() == '3aa9cf1c3ab395c8258e7321604f83b9edc9a89a2e49753d400ebb039b9a06e0', 'Changed mathlib LocalRing source')
    return [str(lean), *FLAGS], env, libs, local


def negatives(command, env, imports, claims, directory):
    """Failed compilations count only when all specified type mismatches appear."""
    from formal_gate import lean_source
    wrong = changes(claims[:len(IDS)])
    text = lean_source(imports, wrong)
    lift_text, expected = lift_mutations()
    for name, source in [('Altered', text), ('WrongLift', lift_text)]:
        path = directory / (name + '.lean')
        path.write_text(source, encoding='utf8', newline='\n')
        run = subprocess.run([*command, path.name], cwd=directory, env=env, capture_output=True,
                             encoding='utf8', errors='replace')
        output = run.stdout + run.stderr
        errors = [line for line in output.splitlines() if re.search(r': error(?:\(|:)', line)]
        require(run.returncode == 1 and ': warning:' not in output, output)
        if name == 'Altered':
            messages = [c['theorem'] + ' does not have the independently specified proposition'
                        for c in wrong]
            require(len(errors) == 2 * len(wrong) and
                    all(sum(line.endswith(msg) for line in errors) == 1 for msg in messages) and
                    sum(': error: Type mismatch' in line for line in errors) == len(wrong), output)
        else:
            matches = re.findall(r'WrongLift\.lean:(\d+):\d+: error: (.*)', output)
            require(len(errors) == len(expected) and
                    sorted((int(i), msg) for i, msg in matches) == sorted(expected), output)
        print('Rejected', name, len(wrong) if name == 'Altered' else len(expected))

    path = directory / 'WrongLiteral.lean'
    lines = [*(f'import {module}' for module in imports),
             '', 'set_option warningAsError true', 'open Finset', '']
    expected_lines = []
    for theorem, prop in literal_changes(claims):
        lines.append(f'example : {prop} := @{theorem}')
        expected_lines.append(len(lines))
    path.write_text('\n'.join(lines) + '\n', encoding='utf8', newline='\n')
    run = subprocess.run([*command, path.name], cwd=directory, env=env, capture_output=True,
                         encoding='utf8', errors='replace')
    output = run.stdout + run.stderr
    errors = [line for line in output.splitlines() if re.search(r': error(?:\(|:)', line)]
    expected_errors = [rf'WrongLiteral\.lean:{line}:\d+: error: Type mismatch'
                       for line in expected_lines]
    require(run.returncode == 1 and ': warning:' not in output and
            len(errors) == len(expected_errors) and
            all(re.fullmatch(pattern, error) for pattern, error in zip(expected_errors, errors)),
            output)
    print('Rejected WrongLiteral', len(expected_errors))


def replay(args):
    sources, order, modules, pins, imports, claims = source_plan()
    if args.cache_modules:
        print(' '.join(modules))
        return
    print(f'{len(order)} source modules, {len(claims)} contracts, {len(pins)} packages.')
    if args.sources_only:
        return
    command, env, libs, local = dependencies(args, modules, pins)
    if args.preflight:
        return
    start = monotonic()
    with tempfile.TemporaryDirectory(prefix='bala-') as workdir:
        work = Path(workdir).resolve()
        out, upstream = work / 'build', work / 'support'
        out.mkdir()
        upstream.mkdir()
        env['LEAN_PATH'] = os.pathsep.join([str(out), str(upstream), *libs])
        # Compile the unmodified upstream file under its basename. A separate search
        # root avoids writes to the mathlib cache, including on Windows.
        subprocess.run([*command, '-R', local.parent, '-o', upstream / 'LocalRing.olean', local],
                       env=env, cwd=upstream, check=True)
        for name in order:
            print('Checking', name, flush=True)
            subprocess.run([*command, '-o', out / (name + '.olean'), sources[name].name],
                           cwd=HERE, env=env, check=True)
        require({p.stem for p in out.glob('*.olean')} == set(order), 'Incomplete build')
        with chdir(work):
            gate = [sys.executable, '-B', SCRIPTS / 'formal_gate.py',
                    HERE / 'theorem-contracts.json', '--', *command]
            subprocess.run(gate, env=env, check=True)
            audit_modules(sources, command, build_dir=out, env=env)
            check_contract_file(PROBLEM, command, env=env)
            negatives(command, env, imports, claims, work)
        source_plan()
    print(f'PASS {len(claims)} contracts, 45 altered propositions, elapsed {monotonic()-start:.2f} seconds.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path)
    parser.add_argument('--packages', type=Path, default=HERE / '.lake/packages')
    mode = parser.add_mutually_exclusive_group()
    for flag in ('--cache-modules', '--sources-only', '--preflight'):
        mode.add_argument(flag, action='store_true')
    try:
        require(sys.flags.optimize == 0, 'Assertions required')
        args = parser.parse_args()
        if args.lean:
            args.lean = args.lean.resolve()
        replay(args)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'Problem 021 verification failed: {exc}\n')

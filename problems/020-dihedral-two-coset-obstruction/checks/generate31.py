"""Regenerate the 31-prime Lean certificates and their coverage manifest."""
import argparse
import json
from dataclasses import dataclass, field
from functools import cache
from math import gcd
from pathlib import Path


MODULUS = 32**31 - 1
WEIGHTS = tuple(32**i + 32**(31 - i) for i in range(1, 16))
SHARDS = 64
MAX_LEAF_SIZE = 2400
COMMON = """import Blocks020
namespace OneOverlap020.Table31
open Words Certificate Radix
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def suffixWeights (k : Nat) : List Nat := (List.range' (k+1) (15-k)).map (pairWeight 31)

def B (cap k rem seed : Nat) := Block 31 26 37 cap (suffixWeights k) rem seed
end OneOverlap020.Table31
"""
HEADER = """namespace OneOverlap020.Table31
open Words Certificate Radix
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
"""
JOIN_START = """theorem closed31 : OneOverlap020.BranchesReject 31 15 26 37 := by
  intro pairs hp cap hc
  have hp' : pairs < 14 := by omega
  have hbatch : AllBelow (fun pp => AllBelow (fun c => Block 31 26 37 c (suffixWeights 1) (pp-c) (26-2*pp+c*pairWeight 31 1)) (pp+1)) 14 :=
    """
JOIN_END = """
  exact at_below _ _ (at_below _ _ hbatch hp') (by omega : cap < pairs+1)

theorem physical31 (S : Finset (DihedralGroup (31*31))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) :
    ¬ (((BasisSpan014.rotations S).card = 26 ∧ (BasisSpan014.reflections S).card = 37) ∨
       ((BasisSpan014.rotations S).card = 37 ∧ (BasisSpan014.reflections S).card = 26)) := by
  exact no_sharp_one_overlap_of_branches 31 5 15 (by decide) (by decide) (by decide) (by decide) (by decide) closed31 S cover

#print axioms physical31
end OneOverlap020.Table31
"""
END_NAMESPACE = "end OneOverlap020.Table31\n"


@cache
def domain_size(cap, position, remaining):
    if remaining > cap * (len(WEIGHTS) - position):
        return 0
    if remaining == 0 or position >= len(WEIGHTS) - 1:
        return 1
    return sum(domain_size(cap, position + 1, remaining - digit)
               for digit in range(min(remaining, cap) + 1))


def words(cap, position, remaining, seed):
    if remaining > cap * (len(WEIGHTS) - position):
        return
    if remaining == 0:
        yield seed
    elif position == len(WEIGHTS) - 1:
        yield seed + remaining * WEIGHTS[position]
    else:
        for digit in range(min(remaining, cap) + 1):
            yield from words(cap, position + 1, remaining - digit,
                             seed + digit * WEIGHTS[position])


@dataclass
class Node:
    name: str
    cap: int
    position: int
    remaining: int
    seed: int
    size: int
    children: list = field(default_factory=list)

    def proposition(self):
        return f"B {self.cap} {self.position} {self.remaining} {self.seed}"

    def certificate(self):
        divisors = set()
        product = 1
        count = 0
        for word in words(self.cap, self.position, self.remaining, self.seed):
            divisor = gcd(word, MODULUS)
            if divisor > 1:
                divisors.add(divisor)
            else:
                product = product * word % MODULUS
            count += 1
        assert count == self.size
        inverse = pow(product, -1, MODULUS)
        return (f"theorem {self.name} : {self.proposition()} :=\n"
                f"  block_checked {sorted(divisors)} {inverse} "
                "(by decide +kernel) (by decide +kernel)\n")


def conjunction(terms):
    proof = "True.intro"
    for term in terms:
        proof = f"⟨{proof}, {term}⟩"
    return proof


def generate(directory):
    directory.mkdir(parents=True, exist_ok=True)
    nodes, leaves, roots = [], [], {}

    def build(cap, position, remaining, seed):
        size = domain_size(cap, position, remaining)
        node = Node(f"b{len(nodes)}", cap, position, remaining, seed, size)
        nodes.append(node)
        if size > MAX_LEAF_SIZE:
            node.children = [build(cap, position + 1, remaining - digit,
                                   seed + digit * WEIGHTS[position])
                             for digit in range(min(remaining, cap) + 1)]
        else:
            leaves.append(node)
        return node

    for pairs in range(14):
        for cap in range(pairs + 1):
            roots[pairs, cap] = build(cap, 1, pairs - cap, 26 - 2 * pairs + cap * WEIGHTS[0])

    # The order and tie break make regeneration deterministic.
    loads = [0] * SHARDS
    groups = [[] for _ in loads]
    for node in sorted((leaf for leaf in leaves if leaf.size), key=lambda leaf: -leaf.size):
        index = min(range(SHARDS), key=loads.__getitem__)
        groups[index].append(node)
        loads[index] += node.size
    assert sum(loads) == 3_703_964
    metadata = []

    def write(name, contents):
        (directory / name).write_text(contents, encoding="utf-8", newline="\n")

    write("Table31Common.lean", COMMON)
    for index, group in enumerate(groups):
        name = f"OneOverlap31Part{index:02}"
        module = ["import Table31Common", HEADER, *(node.certificate() for node in group),
                  END_NAMESPACE]
        write(name + ".lean", "\n".join(module))
        metadata.append([name, len(group), loads[index]])

    join = ["import BranchPhysical", *(f"import {name}" for name, _, _ in metadata), HEADER]
    for node in reversed(nodes):
        declaration = f"theorem {node.name} : {node.proposition()} :="
        if node.size == 0:
            join.append(f"{declaration} block_empty (by decide +kernel)\n")
        elif node.children:
            children = conjunction(child.name for child in node.children)
            join.append(f"{declaration}\n  @block_cons 31 26 37 {node.cap} {WEIGHTS[node.position]} "
                        f"{node.remaining} {node.seed} (suffixWeights {node.position + 1}) {children}\n")
    for pairs in range(14):
        children = conjunction(roots[pairs, cap].name for cap in range(pairs + 1))
        join.append(f"theorem roots{pairs} : AllBelow (fun cap => Block 31 26 37 cap (suffixWeights 1) "
                    f"({pairs}-cap) (26-2*{pairs}+cap*pairWeight 31 1)) {pairs+1} :=\n  {children}\n")
    join.append(JOIN_START + conjunction(f"roots{i}" for i in range(14)) + JOIN_END)
    write("OneOverlap31Complete.lean", "\n".join(join))
    manifest = {"coverage": sum(loads), "leaf_count": len(leaves), "total_nodes": len(nodes),
                "groups": metadata}
    write("partition31.json", json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the Lean files and partition31.json")
    generate(parser.parse_args().output)

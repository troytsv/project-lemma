"""Render crawlable preprint pages and verify local PDF copies against release assets."""
from datetime import datetime
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
import subprocess
from string import Template

from audit_release import PROJECT
from paper_bibtex import bibtex
from catalogue_inputs import INTERVAL_SOURCE, Inputs, has_tagged_audit
from referee_evidence import main_receipt, referee_receipt
from referee_statements import ROOT, check_statement, contract_inventory
from site_metadata import AUTHOR, ORCID, PERSON, SITE, preview

PUBLIC = "https://github.com/" + PROJECT
ORCIDS = {AUTHOR: ORCID}
# A note follows one specific argument and its page numbers, even if a later
# edition has the same title. Never attach it by paper number alone.
READING_NOTES = {
    "fourteen-block-deficits-v5.0.0": ("018-v5-count.md", "Why ten patterns are impossible"),
    "six-point-reflections-v2.0.0": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "dihedral-two-coset-obstruction-v2.0.0": ("020-v2-profiles.md", "How to reproduce the small cases"),
    "fifteen-block-coverings-v1.0.0": ("022-v1-transversal.md", "Why a label cannot meet four rows"),
    "fourteen-block-deficits-v5.0.1": ("018-v5-count.md", "Why ten patterns are impossible"),
    "six-point-reflections-v2.0.1": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "six-point-reflections-v2.0.2": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "dihedral-two-coset-obstruction-v2.0.1": ("020-v2-profiles.md", "How to reproduce the small cases"),
    "fifteen-block-coverings-v1.0.1": ("022-v1-transversal.md", "Why a label cannot meet four rows"),
    "fourteen-block-deficits-v5.0.2": ("018-v5-count.md", "Why ten patterns are impossible"),
    "six-point-reflections-v2.0.3": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "dihedral-two-coset-obstruction-v2.0.2": ("020-v2-profiles.md", "How to reproduce the small cases"),
    "fifteen-block-coverings-v1.0.2": ("022-v1-transversal.md", "Why a label cannot meet four rows"),
    "fourteen-block-deficits-v5.0.3": ("018-v5-count.md", "Why ten patterns are impossible"),
    "six-point-reflections-v2.0.4": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "dihedral-two-coset-obstruction-v2.0.3": ("020-v2-profiles.md", "How to reproduce the small cases"),
    "fifteen-block-coverings-v1.0.3": ("022-v1-transversal.md", "Why a label cannot meet four rows"),
    "fourteen-block-deficits-v5.0.4": ("018-v5-count.md", "Why ten patterns are impossible"),
    "fourteen-block-deficits-v5.0.5": ("018-v5-count.md", "Why ten patterns are impossible"),
    "six-point-reflections-v2.0.5": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "six-point-reflections-v2.0.6": ("019-v2-deletion.md", "How to check the five deletion cases"),
    "dihedral-two-coset-obstruction-v2.0.4": ("020-v2-profiles.md", "How to reproduce the small cases"),
    "fifteen-block-coverings-v1.0.4": ("022-v1-transversal.md", "Why a label cannot meet four rows"),
}


def reading_note(tag, repo=ROOT):
    if tag not in READING_NOTES:
        return ""
    path, label = READING_NOTES[tag]
    note = Path(repo) / "reading" / path
    if not note.is_file() or f"/releases/download/{tag}/{tag}.pdf#page=" not in note.read_text(encoding="utf-8"):
        return ""
    return f' · <a href="{PUBLIC}/blob/main/reading/{path}">{escape(label)}</a>'


RELATED_RECORDS = {
    "001": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-11-000028)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000028&version=1",
    }],
    "006": [{
        "@type": "WebPage",
        "name": "House of Graphs · 57-vertex nut graph (Graph 58271)",
        "alternateName": "57-vertex example",
        "url": "https://houseofgraphs.org/graphs/58271",
        "description": "The 57-vertex nut graph for n = 3 has 450 edges, two vertex orbits and three edge orbits.",
    }],
    "016": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-08-000054)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000054&version=1",
    }, {
        "@type": "WebPage",
        "name": "Askully · discussion of v1.0.2",
        "alternateName": "v1.0.2",
        "url": "https://askully.org/posts/ASK-2612.00007/",
    }],
    "017": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-13-000025)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000025&version=1",
    }],
    "018": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000098)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000098&version=1",
    }],
    "019": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000099)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000099&version=1",
    }],
    "021": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000100)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000100&version=1",
    }],
    "022": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000101)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000101&version=1",
    }],
    "024": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000103)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000103&version=1",
    }, {
        "@type": "WebPage",
        "name": "Askully · discussion of v1.0.3",
        "alternateName": "v1.0.3",
        "url": "https://askully.org/posts/ASK-2612.00026/",
    }],
    "025": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000104)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000104&version=1",
    }],
    "026": [{
        "@type": "CreativeWork",
        "name": "Palomar Registry · formal proof (PALOMAR-2026-12-24-000105)",
        "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000105&version=1",
    }, {
        "@type": "WebPage",
        "name": "Askully · discussion of v1.0.3",
        "alternateName": "v1.0.3",
        "url": "https://askully.org/posts/ASK-2612.00009/",
    }],
    "030": [{
        "@type": "WebPage",
        "name": "Askully · discussion of v1.0.0",
        "alternateName": "v1.0.0",
        "url": "https://askully.org/posts/ASK-2612.00024/",
    }],
    "031": [{
        "@type": "WebPage",
        "name": "Askully · discussion of v1.0.0",
        "alternateName": "v1.0.0",
        "url": "https://askully.org/posts/ASK-2612.00027/",
    }],
    "032": [{
        "@type": "WebPage",
        "name": "House of Graphs · 119-vertex nut graph (Graph 58301)",
        "alternateName": "119-vertex example",
        "url": "https://houseofgraphs.org/graphs/58301",
        "description": "Figure 1 illustrates the step rule for this graph on 17 × 7 vertices. Its 1,008 edges fall into three orbits of sizes 252, 252 and 504.",
    }, {
        "@type": "Dataset",
        "creator": {"@type": "Person", "name": "Troy Valiyaparampil",
                    "sameAs": "https://orcid.org/0009-0009-3573-9175"},
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "distribution": {"@type": "DataDownload", "encodingFormat": "graph6",
                         "contentUrl": SITE + "papers/032/nut-graph-323.g6"},
        "name": "Download the 323-vertex nut graph (graph6)",
        "alternateName": "323-vertex example",
        "url": SITE + "papers/032/nut-graph-323.g6",
        "description": "The first row of Table 2 with steps 1, 7 and 11 modulo 19 gives this graph with 2,736 edges. "
                       "Number the vertices from zero as 19a + i, where i is the index modulo 19. "
                       "Labels a from 0 to 8 have degree 16 and labels 9 to 16 have degree 18. "
                       "The maximum degree of 18 is optimal under the 17-cell condition of Theorem 2.",
    }],
}
HEXAGON_WORKS = {
    "001": ("2612.04550v1", "1.0.4"),
    "002": ("2612.04562v1", "2.0.4"),
    "003": ("2612.04583v1", "1.0.5"),
    "004": ("2612.04584v1", "2.0.6"),
    "005": ("2612.04568v1", "1.0.5"),
    "006": ("2612.04558v1", "1.0.5"),
    "007": ("2612.04571v1", "1.0.4"),
    "008": ("2612.04585v1", "1.0.5"),
    "009": ("2612.04565v1", "1.0.5"),
    "010": ("2612.04573v1", "1.0.4"),
    "011": ("2612.04576v1", "3.0.5"),
    "012": ("2612.04578v1", "1.0.5"),
    "013": ("2612.04580v1", "6.0.5"),
    "014": ("2612.04581v1", "1.0.5"),
    "015": ("2612.04586v1", "1.0.5"),
    "016": ("2612.03648v2", "1.0.5"),
    "017": ("2612.04153v2", "1.0.5"),
    "018": ("2612.04552v1", "5.0.4"),
    "019": ("2612.04557v1", "2.0.5"),
    "020": ("2612.04582v1", "2.0.4"),
    "021": ("2612.04566v1", "1.0.4"),
    "022": ("2612.04150v2", "1.0.4"),
    "024": ("2612.04555v1", "1.0.3"),
    "025": ("2612.04152v2", "1.0.3"),
    "026": ("2612.03511v2", "1.0.4"),
    "027": ("2612.06676v1", "1.0.0"),
    "028": ("2612.06678v1", "1.0.0"),
    "029": ("2612.06679v1", "1.0.0"),
    "030": ("2612.06677v1", "1.0.0"),
    "031": ("2612.06675v1", "1.0.0"),
    "032": ("2612.06680v1", "1.0.0"),
    "033": ("2612.06681v1", "1.0.0"),
    "034": ("2612.08980v1", "1.0.1"),
    "035": ("2612.09584v1", "1.0.0"),
    "036": ("2612.09586v1", "1.0.0"),
    "037": ("2612.09597v1", "1.0.0"),
    "038": ("2612.09683v1", "1.0.0"),
    "039": ("2612.10015v1", "1.0.0"),
    "040": ("2612.10649v1", "1.0.0"),
}
for number, (versioned_id, edition) in HEXAGON_WORKS.items():
    identifier, version = versioned_id.rsplit("v", 1)
    RELATED_RECORDS.setdefault(number, []).append({
        "@type": "WebPage",
        "name": f"Hexagon · preprint {versioned_id} (Project Lemma v{edition})",
        "alternateName": f"v{version} · Project Lemma v{edition}",
        "url": f"https://hexagonmath.org/{identifier}",
    })

HEAD = Template((Path(__file__).resolve().parents[1] / "templates/citation-head.html").read_text(encoding="utf-8").rstrip())
# These texts describe the named releases and stay fixed when a paper is revised.
RELEASE_CLAIMS = {
    "interval-chomp-counterexample-v1.0.0": "For every odd a ≥ 39, the opening 11a − 8 wins Chomp on the numerical semigroup generated by a through 2a − 6. This disproves Conjecture 8.1 of García-Marco and Knauer.",
    "dihedral-two-coset-obstruction-v2.0.0": "In the dihedral group of order 2p² for primes p ≥ 7, neither the rotation nor the reflection exponents of a difference basis of size 2p+1 occupy exactly two classes modulo p. Both orientations occur at p=5. The one-overlap splits 5+10, 10+17 and 26+37 are impossible at p=7, 13 and 31 respectively, in either orientation. Both 2+5 orientations occur at p=3.",
    "six-point-reflections-v1.0.0": "Six integers with no three in arithmetic progression determine at least 26 reflections. Exactly four sets attain the minimum up to translation and scaling.",
    "simple-three-design-v6.0.0": "In any simple 3-(16,7,5) design, distinct blocks intersect in at most five points. Deleting any three points preserves all 80 blocks as distinct sets. The paper does not decide whether such a design exists.",
    "fifteen-block-maxima-v1.0.0": "For fifteen blocks of capacity k ≥ 13, the maximum order agrees with the formula of Paper 022 except at k = 26, where it is 86. The extension to 2 ≤ k ≤ 12 uses the exclusions in Papers 002 and 027.",
    "nut-graphs-order-17n-v1.0.0": "For nut graphs of order 17p with two vertex orbits and three undirected edge orbits, the degree minimum at primes p > 17 is determined under a 17-cell hypothesis. For each fixed degree bound, the same existence test holds without that hypothesis at sufficiently large primes.",
    "mills-14-v1.0.0": "Give the edges of an intersecting hypergraph on fourteen vertices nonnegative weights that sum to one. The smallest possible maximum vertex load is 7/23.",
    "cover-40-12-2-v2.0.0": "C(v,k,2) counts the fewest blocks of capacity k covering every pair of v points. C(40,12,2) is 16, and the paper gives the exact values for C(10s,3s,2) at every positive integer s.",
    "four-point-restricted-sums-v1.0.1": "In a prime field of order p ≥ 17, four progression-free points give at least eight values 2b−c with b≠c. Separately, for subsets A,B of a prime field of order p with |B| = 4, |A| = k ≥ 7 and k+8 ≤ p+1, exactly k+2 sums a+b with a≠b rule out |A+B| = p−1.",
    "sparse-critical-sumsets-v2.0.1": "For five progression-free points in a prime field, the values 2b−c, including b=c, number at least 16 in general and at least 17 for p ≥ 19. Both bounds are sharp.",
    "interval-semigroup-chomp-v1.0.0": "Of the 22 Chomp games marked for bounded search in García-Marco and Knauer’s Table 1, Alice wins nine and Bob wins thirteen. The proof covers all openings on the infinite semigroups.",
    "nut-graphs-order-19n-v1.0.0": "A nut graph has a one-dimensional adjacency kernel generated by a vector without zero entries. For every odd n ≥ 3 the construction gives one on 19n vertices with exactly two vertex orbits and three edge orbits.",
    "dihedral-difference-bases-v1.0.0": "A difference basis is a subset whose quotients cover the whole group. For a dihedral group of order 2p² with p an odd prime, at least 2p+1 elements are required. A 15-element basis attains the bound at order 98.",
    "petersen-gap-labellings-v1.0.0": "The vertex-gap number is the least h for which labels from 0 to h−1 induce a proper colouring by gaps. It is three for P(n,k) with odd k ≥ 3 and odd n ≥ 9k, and for every odd n > 2k when k = 3, 5 or 7.",
    "zebra-paths-v1.0.0": "A zebra moves two squares in one coordinate and three in the other. A path without repeated squares can visit at most 54, 59, 63 and 133 squares on 5×11, 5×12, 5×13 and 15×9 boards, respectively, and each maximum is attained.",
    "latin-rectangle-imbalance-v1.0.0": "Imbalance I sums the absolute deviations of the unordered-pair symbol distances from their mean. For every k×n Latin rectangle with k ≥ 1, 12I ≥ n³−n−2kn(n+1). The fixed-row minimum divided by n³ has limit inferior at least 1/12.",
    "two-row-latin-imbalance-v3.0.0": "For two-row Latin rectangles, Lean verifies the finite lower bound for every positive n divisible by 48. By Li and Ganesh’s convergence theorem, the limiting minimum imbalance divided by n³ is at least 1047949/9600000.",
    "simple-four-design-v1.0.0": "No automorphism of a simple 4-(13,6,6) design cycles five points and fixes the other eight. For unions of 22 distinct six-set orbits under translation modulo 13, the least positive sum of squared deviations from six, counting each four-set orbit once, is six.",
    "simple-three-design-v5.0.0": "A simple 3-(16,7,5) design would cover each triple five times using distinct seven-point blocks. Fixing 35 blocks through one point, rational weights in [0,1] complete all 560 triple equations. Integral existence remains open.",
    "dihedral-difference-bases-242-v1.0.0": "A difference basis has quotients covering the whole group. In the dihedral group of order 242 the unrestricted minimum is 23 or 24, and it is 24 when the rotation exponents form a coset of the subgroup of order eleven.",
    "petersen-gap-step-four-v1.0.0": "The vertex-gap number of P(n,4) is three for every n ≥ 9. A minimum labelling can fix the whole outer cycle at its smallest label except at n = 9, 12 and 17.",
    "petersen-gap-conjecture-v1.0.0": "For P(n,k) with 0 < 2k < n, the vertex-gap number is four at (3,1) and (6,2), two when n is even and k is odd, and three otherwise.",
    "mills-14-extremizers-v1.0.0": "In an intersecting hypergraph on fourteen vertices, suppose nonnegative edge weights total 23/7 and every vertex load is at most one. Removing zero-weight edges leaves Barker’s weighted split plane up to relabelling.",
    "fourteen-block-deficits-v4.0.0": "N₁₄(k) is the largest number of points whose pairs can be covered by at most fourteen blocks of capacity k. From k = 91 it is ⌊23k/7⌋, reduced by one in nine residue classes modulo 21. At capacity 111, covering 364 points needs fifteen blocks.",
}

# These manuscript revisions were checked against the named predecessor's proofs and contracts.
EDITORIAL_PREDECESSORS = {
    "interval-chomp-counterexample-v1.0.3": "interval-chomp-counterexample-v1.0.2",
    "six-point-reflections-v1.0.1": "six-point-reflections-v1.0.0",
    "simple-three-design-v6.0.1": "simple-three-design-v6.0.0",
    "interval-semigroup-chomp-v1.0.1": "interval-semigroup-chomp-v1.0.0",
    "petersen-gap-step-four-v1.0.1": "petersen-gap-step-four-v1.0.0",
    "dihedral-difference-bases-242-v1.0.1": "dihedral-difference-bases-242-v1.0.0",
    "simple-four-design-v1.0.1": "simple-four-design-v1.0.0",
    "petersen-gap-labellings-v1.0.1": "petersen-gap-labellings-v1.0.0",
    "mills-14-extremizers-v1.0.1": "mills-14-extremizers-v1.0.0",
    "nut-graphs-order-19n-v1.0.1": "nut-graphs-order-19n-v1.0.0",
    "sparse-critical-sumsets-v2.0.2": "sparse-critical-sumsets-v2.0.1",
    "zebra-paths-v1.0.1": "zebra-paths-v1.0.0",
    "two-row-latin-imbalance-v3.0.1": "two-row-latin-imbalance-v3.0.0",
    "petersen-gap-conjecture-v1.0.1": "petersen-gap-conjecture-v1.0.0",
    "fourteen-block-deficits-v4.0.1": "fourteen-block-deficits-v4.0.0",
}


def series_entry(repo, tag):
    path = Path(repo) / "editions/series.json"
    return json.loads(path.read_bytes()).get(tag) if path.is_file() else None


def validated_edition(repo, tag):
    """Reject a changed, invented or silently removed reference to a verified proof."""
    row = series_entry(repo, tag)
    ref = f"refs/tags/{tag}"
    path = "editions/series.json"
    if row is None and not git(repo, "ls-tree", "--name-only", ref, "--", path).strip():
        return None
    frozen = json.loads(git(repo, "show", f"{ref}:{path}")).get(tag)
    if row != frozen:
        raise ValueError(f"Series record differs from the tagged evidence for {tag}")
    return row


def release_claim(tag, summary, repo=ROOT):
    """Follow only recorded editorial revisions back to the reviewed claim."""
    seen = set()
    while tag not in seen:
        seen.add(tag)
        edition = series_entry(repo, tag)
        prior = edition["predecessor"] if edition else EDITORIAL_PREDECESSORS.get(tag)
        if prior is None:
            return RELEASE_CLAIMS.get(tag, summary.replace("$", ""))
        if prior.rsplit("-v", 1)[0] != tag.rsplit("-v", 1)[0]:
            raise ValueError(f"Different paper in editorial history for {tag}")
        tag = prior
    raise ValueError(f"Cycle in editorial history at {tag}")


def reading_feature(tag):
    """An example or annotated statement belongs to one reviewed release."""
    if not re.fullmatch(r"[a-z0-9-]+-v\d+\.\d+\.\d+", tag):
        return ""
    template = Path(__file__).resolve().parents[1] / "templates" / (tag + ".html")
    if not template.is_file():
        return ""
    return "\n" + template.read_text(encoding="utf-8").rstrip()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def manuscript_source(repo, prefix, paths, main):
    files = sorted(name for name in paths if name.startswith("paper/") and
                   name.endswith((".tex", ".bib")) and name != "paper/paper.tex")
    parts = [b"===== paper.tex =====\n", main]
    for name in files:
        parts.extend((f"\n\n===== {name[6:]} =====\n".encode(), git(repo, "show", f"{prefix}/{name}")))
    return b"".join(parts) + b"\n\n===== End of source =====\n"


def paper_path(number):
    if not re.fullmatch(r"[0-9]{3,}", number):
        raise ValueError(f"Invalid numbered paper: {number}")
    return f"papers/{number}/"


def workflow_url(tag):
    workflow = tag.rsplit("-v", 1)[0] + ".yml"
    return f"{PUBLIC}/actions/workflows/{workflow}?query=branch%3Amain"


def abstract_text(tex):
    """Keep the full abstract and retain conventional text notation for inline math."""
    match = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, re.S)
    if not match:
        raise ValueError("Missing manuscript abstract")
    abstract = match[1].strip()
    if r"\ifproofgate" in abstract:
        mode = re.search(r"\\proofgate(true|false)\b", tex)
        if not mode:
            raise ValueError("Abstract proof-gate branch has no manuscript setting")
        abstract = re.sub(
            r"\\ifproofgate(.*?)\\else(.*?)\\fi",
            lambda match: match[1 if mode[1] == "true" else 2], abstract, flags=re.S,
        )
    # The nonbreaking box affects line wrapping only. Keep rejecting
    # unsupported commands in its contents and in unrelated TeX.
    abstract = re.sub(r"\\mbox\{(\\\((?:[^{}]|\{[^{}]*\})*\\\))\}", r"\1", abstract)
    replacements = {
        r"m\binom{k}{t}": "m · C(k,t)",
        r"\prod_j": "∏ⱼ ", r"\sum_j": "∑ⱼ", r"p^{a_j}": "p^(aⱼ)",
        r"\ker": " ker", r"\to": " → ",
        "\\'{i}": "í", r'\"uredi': "üredi", r"\v{S}": "Š",
        r"\in": " ∈ ", r"\subseteq": " ⊆ ", r"\Fp": "𝔽ₚ", r"\Z": "ℤ", r"\Phi": "Φ", r"\lim": "lim ",
        r"\alpha": "α", r"\pi": "π",
        r"\bmod": " mod ", r"\mid": " divides ", r"\times": "×",
        r"\ge": " ≥ ", r"\le": " ≤ ", r"\lfloor": "⌊", r"\rfloor": "⌋",
        r"\max": "max", r"\min": "min", r"\cdot": " · ",
        r"3h\,2^{c-1}": "3h · 2^(c−1)", r"\ ": " ",
        r"\mathbb Z^r": "ℤʳ", r"2^{\ell_i}": "2^(ℓᵢ)", r"\sum_i\ell_i": "∑ᵢ ℓᵢ",
        r"\sqrt": "√", r"\{": "{", r"\}": "}", r"\(": "", r"\)": "",
        "$": "", "~": " ",
    }
    for source, target in replacements.items():
        if re.fullmatch(r"\\[A-Za-z]+", source):
            pattern = re.escape(source) + r"(?![A-Za-z])"
            if source in (r"\times", r"\alpha", r"\pi"):
                # Drop a TeX delimiter before one variable, as in k\times n.
                pattern += r"(?:[ \t]+(?=[A-Za-z]\b))?"
            abstract = re.sub(pattern, lambda _: target, abstract)
        else:
            abstract = abstract.replace(source, target)
    if "\\" in abstract:
        raise ValueError(f"Unsupported TeX in abstract: {abstract}")
    abstract = re.sub(r"_(?:\{(\d+)\}|(\d+))", lambda m: (m[1] or m[2]).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")), abstract)
    abstract = re.sub(r"\^(\d+)", lambda m: m[1].translate(str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")), abstract)
    abstract = abstract.replace("M_n", "Mₙ")
    return [" ".join(paragraph.split()) for paragraph in re.split(r"\n\s*\n", abstract)]


def citation_fields(cff, tex, release):
    def field(key):
        match = re.search(rf"^{key}:\s*([^\r\n]+)", cff, re.M)
        if not match:
            raise ValueError(f"Missing {key} in release CITATION.cff")
        return match[1].strip().strip("\"'")

    block = re.search(r"^authors:[ \t]*\r?\n((?:[ \t]+[^\n]*\n?)+)", cff, re.M)
    if not block:
        raise ValueError("Missing manuscript authors in release CITATION.cff")
    authors = []
    for person in re.split(r"(?m)^\s*-\s+", block[1])[1:]:
        fields = dict(re.findall(r"(?m)^\s*(given-names|family-names):[ \t]*([^\r\n]+)", person))
        if set(fields) != {"given-names", "family-names"}:
            raise ValueError("Unsupported author entry; review the release citation before publishing")
        authors.append(" ".join(fields[key].strip().strip("\"'") for key in ("given-names", "family-names")))
    if not authors:
        raise ValueError("Empty manuscript author list in release CITATION.cff")
    released = release["published_at"][:10]
    if re.search(r"^date-released:", cff, re.M):
        dated = field("date-released")
    else:
        match = re.search(r"\\date\{(\d{1,2} [A-Za-z]+ \d{4})", tex)
        dated = datetime.strptime(match[1], "%d %B %Y").date().isoformat() if match else released
    if datetime.strptime(dated, "%Y-%m-%d").date().isoformat() != dated:
        raise ValueError("Expected an ISO edition date")
    return field("title"), authors, dated, released


# Short, directional reading paths. A related paper need not be a proof dependency.
READ_NEXT = {
    "048": (("051", "Why 36 starting positions can beat 44 at length 48"),),
    "051": (("048", "Why three independent checks suffice at every doubling from twelve"),),
    "042": (
        ("050", "Why 2,212 meetings of nine fall short for groups of six among 25 people"),
        ("053", "How changing the weights gives a total domination bound below one third"),
    ),
    "053": (("042", "How fractional weights bound the number of whole sets needed"),),
    "050": (
        ("042", "How counting absences gives lower bounds for covering designs"),
        ("054", "How 18,174 lists cover every group of 13 among 4,096 people"),
    ),
    "054": (("050", "Why 2,212 meetings of nine fall short for groups of six among 25 people"),),
    "047": (("049", "A one-chain test when exactly t blocks are missing"),),
    "049": (
        ("047", "How exchanging four blocks for one leaves no legal move on eight points"),
        ("052", "Why every packing of 39 six-sets on twenty points extends to 40"),
    ),
    "052": (("049", "How to test whether a packing extends to a Steiner system"),),
    "040": (
        ("031", "Which orders already fit in fifteen blocks"),
        ("022", "An earlier interval requiring sixteen blocks"),
        ("018", "Where fourteen blocks stop at capacity 24"),
    ),
    "023": (("035", "Which openings force a win in interval Chomp?"),),
    "035": (("026", "How offset six refutes the parity conjecture"),
            ("005", "Twenty-two individual interval games"),
            ("034", "How hard is the game on general numerical semigroups?")),
    "034": (("035", "Exact winning openings for interval-generated semigroups"),
            ("026", "A counterexample to the interval Chomp conjecture"),
            ("005", "Twenty-two individual games on interval-generated semigroups")),
    "001": (("017", "Why the optimal arrangement is unique"),
            ("018", "How the fractional bound applies to fourteen-block pair coverings")),
    "002": (
        ("018", "What changes when the number of blocks is fixed"),
        ("031", "How the forty-point exclusion settles three capacities"),
    ),
    "003": (
        ("004", "What changes with five points"),
        ("030", "Lost sums and the sharp all-prime bound"),
    ),
    "004": (
        ("019", "Six-point minima and equality cases in prime fields"),
        ("030", "Lost sums and the sharp all-prime bound"),
        ("038", "Four prescribed translates in arbitrary abelian groups"),
    ),
    "038": (("004", "An earlier sumset bound for progression-free integers"),),
    "005": (("035", "The eventual rule for all interval offsets"),
            ("026", "A counterexample to the interval Chomp conjecture"),
            ("034", "The complexity of deciding who wins from the gap table")),
    "006": (
        ("029", "A construction on 2,839 vertices and the full list of 66 orders"),
        ("032", "Sharp degree bounds with 17 equal cells for prime cofactors above 17"),
        ("033", "The least regular degree at almost every odd order"),
    ),
    "007": (("014", "How close the bound comes for a 121-gon"),),
    "008": (
        ("015", "An even inner step and the case of step four"),
        ("016", "The complete classification for all steps"),
    ),
    "009": (("024", "The six-row construction and exact bounds"),),
    "010": (("036", "Limits for fixed heights of two or more and bounds for growing heights"),
            ("011", "Sharper bounds for two rows"),
            ("039", "The sharp height threshold for the cubic lower bound")),
    "011": (("010", "The argument for any fixed number of rows"),
            ("036", "What changes when the number of rows grows")),
    "036": (("039", "The sharp cutoff and the two roundings at equality"),
            ("010", "The earlier cubic lower bound"),
            ("011", "A sharper lower bound for two rows")),
    "039": (("036", "The cubic bounds below the cutoff and the fixed-height limits"),
            ("010", "A lower bound from the first row")),
    "012": (("013", "A related existence problem for triples"),),
    "013": (("012", "Symmetry restrictions in a related four-design"),),
    "014": (("020", "Why two residue classes cannot suffice"),),
    "015": (("016", "How the step-four construction fits the full solution"),),
    "016": (("008", "A construction for odd inner steps"),
            ("015", "A worked special case with inner step four")),
    "017": (("018", "How uniqueness predicts rounding losses"),),
    "018": (
        ("001", "Where the fourteen-machine bound comes from"),
        ("022", "What changes with a fifteenth block"),
        ("040", "Why the minimum jumps from fifteen to seventeen at capacity 24"),
    ),
    "019": (
        ("004", "Five-point bounds in prime cyclic groups"),
        ("028", "Sharp erasure bounds for seven progression-free integers"),
        ("030", "Lost sums and the sharp all-prime bound"),
    ),
    "020": (("007", "Where the lower bound of 2p+1 comes from"),),
    "022": (
        ("018", "The transition from fourteen to fifteen blocks"),
        ("031", "Why the formula works from 27 onward and fails at 26"),
        ("040", "The full interval requiring exactly sixteen blocks"),
    ),
    "024": (
        ("009", "Longest zebra paths on four other boards"),
        ("025", "What changes at seven and eight rows"),
    ),
    "025": (("024", "Longest zebra paths on six-row boards"),
            ("037", "Prescribing a jump in a longest path for larger steps")),
    "037": (("025", "The seven-row argument for the jump position"),
            ("024", "When equal colour counts force a halfway jump")),
    "026": (("035", "All winning openings and the sharp common threshold at offset six"),
            ("005", "Twenty-two individual games on interval-generated semigroups"),
            ("034", "The complexity of deciding who wins from the gap table")),
    "027": (("031", "Where capacity seven fits in the fifteen-block formula"),),
    "028": (("019", "Six-point deletion over the integers and prime fields"),),
    "029": (
        ("006", "The earlier 19n construction for odd n ≥ 3"),
        ("032", "Why no 2,839-vertex example admits the required 17 cells"),
        ("033", "The least regular degree at almost every odd order"),
    ),
    "030": (
        ("003", "Four-point reflections"),
        ("004", "Sharp five-point bounds"),
        ("019", "Six-point minima at every prime"),
    ),
    "031": (
        ("022", "The original formula and its equality cases"),
        ("002", "The exclusion on forty points"),
        ("027", "The exclusion on twenty-three points"),
        ("040", "How many more points a sixteenth block can cover"),
    ),
    "032": (
        ("029", "A 2,839-vertex example that cannot have the 17 cells"),
        ("006", "The 19n construction for odd n ≥ 3"),
        ("033", "The least regular degree at almost every odd order"),
    ),
    "033": (
        ("032", "Sharp maximum degree bounds for order 17p under a partition condition"),
        ("006", "The 19n construction for odd n ≥ 3"),
        ("029", "Examples at 66 specified orders"),
    ),
}


def reading_links(folder, revision, paths, current=False):
    number = folder.split("-")[0]
    guide = "GUIDE.md" if "GUIDE.md" in paths else "README.md"
    prior = next((p for p in ("solution/PRIORITY.md", "PRIORITY.md", "REFERENCES.md")
                  if p in paths), None)
    if guide not in paths or not prior:
        raise ValueError(f"{folder}: identify a reader guide and prior work for this edition")
    root = f"{PUBLIC}/blob/{revision}/problems/{folder}"
    # Keep editorial corrections visible, but avoid directing readers to a different paper.
    guide_url = f"{PUBLIC}/blob/main/problems/{folder}/{guide}" if current else f"{root}/{guide}"
    links = [f'<a href="{guide_url}">Reader’s guide</a>', f'<a href="{root}/{prior}">Prior work</a>']
    return " · ".join(links)


def author_line(authors):
    return ", ".join(
        escape(name) + (f' <a href="{ORCIDS[name]}" rel="author">ORCID</a>' if name in ORCIDS else "")
        for name in authors
    )


def render_paper(*, title, authors, date, published, abstract, claim, canonical, pdf_name,
                 release, proof, folder, tag, version, revision, record, evidence, receipt, has_interface,
                 main_audit=None, related_records=(), later_audit=False, reader_links="", audit_sheet=None,
                 reader=None, edition=None, identity=None, focus="", repo=ROOT):
    pdf = canonical + pdf_name
    number = folder.split("-", 1)[0]
    if number == "035":
        # Keep the short differences in the interval formulas together in print and on phones.
        def interval_text(p):
            for expr, plain in (("[a,2a-c]", "[a, 2a−c]"), ("c<a", "c < a"),
                                ("4c-3", "4c−3"), ("c=2,4", "c = 2, 4"),
                                ("c/2-1", "c/2−1"), ("a-1", "a−1")):
                p = p.replace(expr, plain)
            return p
        abstract = [interval_text(p) for p in abstract]
    if number == "037":
        abstract = [p.replace("r-1", "r−1").replace("n-2", "n−2").replace("r=3,4,5,6,8,10", "r = 3, 4, 5, 6, 8, 10")
                    for p in abstract]
    reference = bibtex(number, title, authors, date, version, release).rstrip()
    article = {
        "@context": "https://schema.org", "@type": "ScholarlyArticle",
        "@id": release,
        "headline": title, "url": canonical, "mainEntityOfPage": canonical,
        "author": [PERSON if name == AUTHOR else {"@type": "Person", "name": name} for name in authors],
        "datePublished": date, "version": version, "abstract": "\n\n".join(abstract),
        "encoding": {"@type": "MediaObject", "contentUrl": pdf, "encodingFormat": "application/pdf"},
        "isPartOf": {"@type": "CreativeWorkSeries", "name": "Project Lemma"},
    }
    topic_link = explanation = ""
    description = claim
    if reader is not None:
        if reader["tag"] != tag or reader["id"] != folder.split("-", 1)[0]:
            raise ValueError("Reader description belongs to a different paper or edition")
        article["keywords"] = reader["keywords"]
        description = reader.get("description", claim)
        topic_link = f'<a href="../../topics/#{escape(reader["slug"])}">{escape(reader["topic"])}</a>'
        explanation = f'<a id="question" href="../../topics/#paper-{reader["id"]}">Short explanation</a>'
    provenance = ""
    if identity:
        commit = identity["release_commit"]
        article["encoding"]["sha256"] = identity["pdf_sha256"]
        provenance = (f'\n      <p class="provenance">Edition <a href="{PUBLIC}/commit/{commit}">'
                      f'<code>{commit[:12]}</code></a> · Proof '
                      f'<a href="{PUBLIC}/commit/{identity["proof_revision"]}">'
                      f'<code>{identity["proof_revision"][:12]}</code></a></p>'
                      f'\n      <p class="digest">PDF SHA-256 <code>{identity["pdf_sha256"]}</code></p>')
    if related_records:
        article["subjectOf"] = related_records
    structured = json.dumps(article, ensure_ascii=False, indent=2).replace("<", "\\u003c")
    head = HEAD.substitute(
        canonical=escape(canonical), title=escape(title), publication_date=escape(date.replace("-", "/")),
        online_date=escape(published.replace("-", "/")),
        keyword_tag=(f'  <meta name="citation_keywords" content="{escape(", ".join(article["keywords"]))}">'
                     if article.get("keywords") else ""),
        author_tags="\n".join(f'  <meta name="citation_author" content="{escape(author)}">' for author in authors),
        pdf_url=escape(pdf), article_json=structured, report_number=folder.split("-", 1)[0],
    )
    # Retain text notation in metadata and show multi-character subscripts in HTML.
    visible = (re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", escape(p)) for p in abstract)
    paragraphs = "\n".join(f"      <p>{paragraph}</p>" for paragraph in visible)
    if folder.startswith("002-"):
        statement_link = '<a href="Statement.lean">Read the Lean statements</a> from the tagged contract inventory.'
    else:
        statement = f"{PUBLIC}/blob/{revision}/problems/{folder}/Statement.lean"
        if has_interface:
            statement_link = f'<a href="{statement}">Lean statements</a>'
        else:
            named_file = "AuditL14.lean" if folder.startswith("001-") else "theorem-contracts.json"
            statement_link = f'<a href="{PUBLIC}/blob/{revision}/problems/{folder}/formal/{named_file}">Release theorem specifications</a>'
            if audit_sheet:
                url = f"{PUBLIC}/blob/{audit_sheet}/problems/{folder}/Statement.lean"
                statement_link += f' · <a href="{url}">Lean statements from the later audit</a>'
    companion = ""
    if edition and folder.startswith("002-"):
        companion = ' <a href="proof-map.pdf">Companion to v2.0.0 (PDF)</a> <a href="proof-map.tex">Companion TeX</a>'
    elif tag == "cover-40-12-2-v2.0.0":
        companion = ' <a href="proof-map.pdf">Reader’s companion (PDF)</a> <a href="proof-map.tex">Companion TeX</a>'
    elif folder.startswith("025-"):
        companion = ' <a href="choices.html">Try the 30 column choices</a>'
    elif folder.startswith("024-"):
        companion = ' <a href="walkthrough.html">Walk through a path</a>'
    citation_file = f"{PUBLIC}/blob/{tag}/problems/{folder}/CITATION.cff"
    prior = edition["predecessor"] if edition else EDITORIAL_PREDECESSORS.get(tag)
    reader_links += reading_note(tag, repo)
    previous_pdf = ""
    if tag.startswith("six-point-reflections-v2.") and tag in READING_NOTES:
        integer = "six-point-reflections-v1.0.1"
        reader_links += f' · <a href="{PUBLIC}/releases/download/{integer}/{integer}.pdf">Earlier integer paper (v1.0.1 PDF)</a>'
    reading = reader_links
    if number in READ_NEXT:
        related = "".join(
            f'<li><a href="../{other}/">{escape(label)} (Paper {other})</a></li>'
            for other, label in READ_NEXT[number])
        reading += "\n      <ul>" + related + "</ul>"
    if prior:
        url = f"{PUBLIC}/releases/download/{prior}/{prior}.pdf"
        previous_pdf = f'\n      <p><a href="{url}">Previous version (v{prior.rsplit("-v", 1)[1]} PDF)</a></p>'
    audit_runs = workflow_url(tag)
    proof_revision = revision
    if edition:
        proof, proof_revision = edition["proof_url"], edition["proof_revision"]
        status = (f'The earlier Lean check covered {edition["contracts"]} theorem contracts. '
                  'This release reused the earlier proof build. The permitted axioms were '
                  '<code>Classical.choice</code>, <code>Quot.sound</code> and <code>propext</code>.')
    elif main_audit:
        audited_sha, run, audited_at = main_audit
        audit_date = escape(audited_at[:10])
        status = (f'<a href="{run}">Passed on <code>main</code></a> at '
                  f'<a href="{PUBLIC}/commit/{audited_sha}"><code>{audited_sha[:12]}</code></a> '
                  f'(run started <time datetime="{audit_date}">{audit_date}</time>). '
                  'Exact theorem types checked. No <code>sorry</code> '
                  'in audited proof modules. Permitted axioms were '
                  '<code>Classical.choice</code>, <code>Quot.sound</code> and <code>propext</code>.')
    elif folder.startswith("002-"):
        status = (f'The <a href="{evidence}">hosted release replay</a> checked all 42 theorem contracts '
                  'at the tagged source revision. It checked the exact types and allowed only '
                  '<code>Classical.choice</code>, <code>Quot.sound</code> and <code>propext</code> in their '
                  'dependencies. This verification covers the named theorems. A complete proof-module '
                  'audit on <code>main</code> has yet to pass.')
    elif receipt:
        status = f'The <a href="{receipt}">tagged proof-module audit</a> checked the released source.'
    else:
        status = 'A successful proof-module audit on <code>main</code> is pending verification.'
    audit_note = ""
    if edition and folder.startswith("001-"):
        audit_note = ('\n      <p>The original replay used Lean 4.24.0. The linked audit covers the Lean 4.36.0 '
                      'Palomar port. It excludes the challenge with seven intentional holes and the '
                      'two elaboration checks.</p>')
    elif edition and folder.startswith("002-"):
        audit_note = (f'\n      <p>The <a href="{PUBLIC}/blob/{tag}/problems/{folder}/hosted-exact-source-receipt.json">'
                      'v2.0.0 supplemental receipt</a> covers the named theorems and their dependencies.</p>')
    elif folder.startswith("001-"):
        palomar = f"{PUBLIC}/blob/main/problems/{folder}/formal"
        audit_note = (
            f'\n      <p>The module audit excludes the earlier <code>Audit.lean</code> and <code>AuditL14.lean</code> '
            f'elaboration checks and the Palomar <a href="{palomar}/Challenge.lean">challenge</a>, which contains '
            f'seven intentional <code>sorry</code> placeholders. The proved '
            f'<a href="{palomar}/Solution.lean">solution</a> is in scope.</p>'
        )
    if tag == "petersen-gap-conjecture-v1.0.1" and revision == "456b8f26b348783dac9dbcf77b61511c6d1fe72f":
        status = (f'The <a href="{PUBLIC}/actions/runs/48826742639">v1.0.1 release checks</a> '
                  'rebuilt the Lean proof and checked all eleven theorem contracts on the tagged source. '
                  'The proof files and certificates match v1.0.0.</p>\n      <p>' + status)
    release_evidence = f'<a href="{evidence}">Release verification</a>'
    if evidence != record:
        release_evidence += f' · <a href="{record}">Publication record</a>'
    if receipt:
        release_evidence += f' · <a href="{receipt}">Tagged proof-module audit</a>'
    if edition:
        label = "v2.0.0 supplemental replay" if folder.startswith("002-") else "Earlier Lean verification"
        release_evidence = (f'<a href="{escape(edition["primary_url"])}">{label}</a> · '
                            f'<a href="{PUBLIC}/blob/main/editions/README.md">Editorial checks</a> · '
                            f'<a href="{record}">Publication record</a>')
    history = ('\n      <p>'
               'The proof-module audit shown here ran later on <code>main</code>.</p>' if later_audit else '')
    related = ""
    if related_records:
        items = []
        for item in related_records:
            link = f'<a href="{escape(item["url"])}">{escape(item["name"])}</a>'
            if item.get("description"):
                link += f'<p>{escape(item["description"])}</p>'
            if item["@type"] == "Dataset":
                label = {"https://creativecommons.org/licenses/by/4.0/": "CC BY 4.0"}.get(
                    item["license"], "Licence")
                link += (f'<p>{escape(item["creator"]["name"])} · '
                         f'<a href="{escape(item["license"])}">{label}</a></p>')
            items.append(f"        <li>{link}</li>")
        links = "\n".join(items)
        related = f"""
    <section aria-labelledby="related-records">
      <h2 id="related-records">Related records</h2>
      <ul>
{links}
      </ul>
    </section>"""
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{escape(title)} | Project Lemma</title>
{preview(title, description, canonical, kind="article")}
  <link rel="alternate" type="text/plain" href="source.txt" title="LaTeX">
{head}
  <link rel="stylesheet" href="../../journal.css">
  <link rel="alternate" type="application/json" href="../../catalogue.json" title="Editions and proofs">
  <link rel="describedby" type="application/json" href="../../verification/receipts/{tag}.json" title="Verification receipt">
</head>
<body>
  <main>
    <nav class="crumbs" aria-label="Project navigation">
      <a href="../../">Project Lemma</a> {topic_link}
      <span>Paper {escape(folder.split("-", 1)[0])}</span>
    </nav>
    <header>
      <h1>{escape(title)}</h1>
      <div class="byline"><span>{author_line(authors)}</span>
        <span class="details"><time datetime="{date}">{date}</time> · Version {version}</span>
      </div>
      <div class="edition"><a class="download" href="{pdf_name}">PDF</a>{companion}
        <a href="source.txt">LaTeX</a>
        <a href="#verification">Lean proof</a>
        <a href="#citation">Cite</a>
        <a href="{release}">Release</a>
      </div>
    </header>
    <section class="abstract" aria-labelledby="abstract">
      <div class="abstract-title"><h2 id="abstract">Abstract</h2>{explanation}</div>
{paragraphs}
    </section>{focus}
    <nav class="resources" aria-label="Further reading">
      {reading}
    </nav>
    <section aria-labelledby="citation">
      <h2 id="citation">Cite this version</h2>
      <p>{escape(", ".join(authors))} ({date[:4]}). <cite>{escape(title)}</cite>.
        Project Lemma, <a href="{release}">version {escape(version)}</a>.</p>
      <div class="bibtex">
        <a href="citation.bib" download="project-lemma-{number}-v{version}.bib">BibTeX</a>
        <a href="{citation_file}">Citation file (CFF)</a>
        <button hidden type="button" aria-live="polite">Copy BibTeX</button>
      </div>
      <details>
        <summary>Show BibTeX</summary>
        <pre><code id="bibtex">{escape(reference)}</code></pre>
      </details>{previous_pdf}
    </section>
    <section aria-labelledby="verification">
      <h2 id="verification">Formal verification (Lean 4)</h2>
      <p>{escape(claim)}</p>
      <ul>
        <li>{statement_link}</li>
        <li><a href="{escape(proof)}">Proof source</a> · <a href="{PUBLIC}/commit/{proof_revision}"><code>{proof_revision[:12]}</code></a></li>
        <li>{release_evidence}</li>
        <li><a href="../../verification/#paper-{folder[:3]}">Verification by paper</a> · <a href="../../verification/receipts/{tag}.json">Receipt (JSON)</a></li>
      </ul>
      <details>
        <summary>Verification history and axioms</summary>{provenance}
        <p>{status}</p>{history}{audit_note}
        <p><a href="{audit_runs}">Lean workflow runs on main</a></p>
      </details>
    </section>{related}
    <footer><a href="../../#preprints">All papers</a>
      <a href="{PUBLIC}/blob/main/AI_DISCLOSURE.md">AI contributions and review</a>
      <a href="{PUBLIC}/blob/main/CONTRIBUTING.md">Corrections</a>
    </footer>
  </main>
  <script>
    if (navigator.clipboard) {{
      const copy = document.querySelector('.bibtex button');
      const entry = document.getElementById('bibtex');
      copy.hidden = false;
      copy.addEventListener('click', async () => {{
        try {{
          await navigator.clipboard.writeText(entry.textContent);
          copy.textContent = 'Copied';
        }} catch {{
          entry.closest('details').open = true;
          window.getSelection().selectAllChildren(entry);
          copy.textContent = 'Text selected';
        }}
        setTimeout(() => copy.textContent = 'Copy BibTeX', 2500);
      }});
    }}
  </script>
</body>
</html>
"""


def verification_urls(repo, folder, version, revision):
    record = f"{PUBLIC}/blob/main/problems/{folder}/PUBLICATION.md"
    directory = Path(repo) / "problems" / folder
    key = f"v{version}.github.release"
    legacy = directory / "publication-actions" / key
    current = Path(repo) / "editions/receipts" / folder / key
    if legacy.exists() and current.exists():
        raise ValueError(f"Duplicate release receipt for {folder} {version}")
    receipt = (legacy if legacy.exists() else current) / "outcome.json"
    if folder.startswith("002-"):
        return record, f"{PUBLIC}/blob/main/problems/{folder}/hosted-exact-source-receipt.json"
    if receipt.is_file():
        document = json.loads(receipt.read_text(encoding="utf-8"))
        if (document.get("key") == key and revision in document.get("evidence", "")
                and document.get("outcome") == "confirmed"):
            return record, f"{PUBLIC}/blob/main/{receipt.relative_to(repo).as_posix()}"
    publication = directory / "PUBLICATION.md"
    if publication.is_file() and not folder.startswith("001-"):
        for paragraph in publication.read_text(encoding="utf-8").split("\n\n"):
            runs = re.findall(r"https://github\.com/troytsv/project-lemma/actions/runs/\d+", paragraph)
            if len(runs) == 1 and (revision in paragraph or revision[:12] in paragraph):
                return record, runs[0]
    if folder.startswith("001-"):
        return record, f"{PUBLIC}/blob/{revision}/problems/{folder}/formal/VERIFICATION.md"
    return record, record


def tagged_pdf(repo, prefix, path, digest):
    """Reuse the existing PDF only if both its asset digest and Git blob match."""
    spec = prefix + "/paper/paper.pdf"
    if path.is_file():
        data = path.read_bytes()
        if "sha256:" + sha256(data).hexdigest() == digest:
            oid = git(repo, "rev-parse", spec).decode().strip()
            import hashlib
            obj = hashlib.new("sha1" if len(oid) == 40 else "sha256")
            obj.update(f"blob {len(data)}\0".encode())
            obj.update(data)
            if obj.hexdigest() == oid:
                return data
            raise ValueError(f"Tagged PDF differs from release asset at {prefix}")
    return git(repo, "show", spec)


def build_paper(repo, entry, release, *, reader=None, inputs=None, catalogue_rows=None):
    number, _, summary, version, pdf_url, proof, release_url = entry
    folder = proof.split("/")[-2]
    tag = release["tag_name"]
    ref = f"refs/tags/{tag}"
    prefix = f"{ref}:problems/{folder}"
    main_tex = git(repo, "show", f"{prefix}/paper/paper.tex")
    tex = main_tex.decode()
    title, authors, date, published = citation_fields(git(repo, "show", f"{prefix}/CITATION.cff").decode(), tex, release)
    abstract = abstract_text(tex)
    asset = next(a for a in release["assets"] if a["browser_download_url"] == pdf_url and a["state"] == "uploaded")
    verified_digest = asset.get("digest")
    if not verified_digest:
        raise ValueError(f"Missing PDF SHA-256 digest at {tag}")
    destination = Path(repo) / "docs" / paper_path(number) / "paper.pdf"
    pdf = tagged_pdf(repo, prefix, destination, verified_digest)
    tagged_digest = "sha256:" + sha256(pdf).hexdigest()
    if not pdf.startswith(b"%PDF-") or tagged_digest != verified_digest:
        raise ValueError(f"Tagged PDF differs from uploaded release asset for {tag}")
    revision = git(repo, "rev-parse", f"{ref}^{{commit}}").decode().strip()
    target = release.get("target_commitish", "")
    if re.fullmatch(r"[0-9a-f]{40}", target) and target != revision:
        raise ValueError(f"GitHub target and local tag disagree for {tag}")
    paths = set(git(repo, "ls-tree", "-r", "--name-only", f"{revision}:problems/{folder}").decode().splitlines())
    edition = validated_edition(repo, tag)
    if edition:
        if (edition["number"], edition["folder"], edition["version"], edition["title"], edition["pdf_sha256"]) != (
                number, f"problems/{folder}", version, title, tagged_digest[7:]):
            raise ValueError(f"Series record differs from tagged paper for {tag}")
        if "PUBLICATION.md" not in paths:
            raise ValueError(f"Missing tagged publication record for {tag}")
        record = f"{PUBLIC}/blob/{tag}/problems/{folder}/PUBLICATION.md"
        evidence = edition["primary_url"]
    else:
        record, evidence = verification_urls(repo, folder, version, revision)
    directory = paper_path(number)
    pdf_name = "paper.pdf"
    path = Path(repo) / "docs" / directory
    problem = Path(repo) / "problems" / folder
    files = {path / "source.txt": manuscript_source(repo, prefix, paths, main_tex)}
    files[path / "citation.bib"] = bibtex(number, title, authors, date, version, release_url).encode()
    if number in {"024", "025"}:
        example = "walkthrough.html" if number == "024" else "choices.html"
        files[path / example] = git(repo, "show", f"{revision}:problems/{folder}/paths/{example}")
    if number == "002":
        inventory = contract_inventory(problem)
        tagged_inventory = git(repo, "show", f"{prefix}/formal/theorem-contracts.json")
        if json.loads(tagged_inventory) != json.loads(inventory.read_bytes()):
            raise ValueError("Paper 002 statement inventory differs from the tagged contracts")
        statement, _, _ = check_statement(problem)
        files[statement] = statement.read_bytes()
        if catalogue_rows is not None and files[statement] != git(repo, "show", f"{ref}:docs/papers/002/Statement.lean"):
            raise ValueError("Paper 002 statement differs from the tagged sheet")
    filename = tag.rsplit("-v", 1)[0] + ".yml"
    if edition:
        receipt, audit = None, None
    elif inputs is not None or (number == "035" and revision == INTERVAL_SOURCE):
        source = inputs if inputs is not None else Inputs([release])
        receipt, audit = source.tagged_audit(repo, number, filename, revision)
    else:
        audit = main_receipt(repo, number, filename)
        receipt = referee_receipt(repo, number, revision, filename)
    manuscript = problem / "paper" / "paper.pdf"
    guide = problem / ("GUIDE.md" if "GUIDE.md" in paths else "README.md")
    same_edition = guide.is_file() and manuscript.is_file() and manuscript.read_bytes() == pdf
    audit_sheet = None
    if audit and number != "002" and "Statement.lean" not in paths:
        audited_prefix = f"{audit[0]}:problems/{folder}"
        audited_paths = git(repo, "ls-tree", "-r", "--name-only", audited_prefix).decode().splitlines()
        if "Statement.lean" in audited_paths:
            inventory_path = "formal/theorem-contracts.json"
            if number == "001" or (inventory_path in paths and
                    git(repo, "show", f"{prefix}/{inventory_path}") ==
                    git(repo, "show", f"{audited_prefix}/{inventory_path}")):
                audit_sheet = audit[0]
    later_audit = bool(audit and release["published_at"] < audit[2]
                       and not has_tagged_audit(repo, revision, f".github/workflows/{filename}"))
    identity = None
    focus = reading_feature(tag)
    if catalogue_rows is not None:
        if not edition and not receipt:
            raise ValueError(f"Missing exact tagged proof receipt for {tag}")
        if "Statement.lean" not in paths and number != "002":
            raise ValueError(f"Missing tagged statements for {tag}")
        identity = catalogue_rows[number] = {
            "title": title, "version": version, "tag": tag, "published": published,
            "article": SITE + directory, "release": release_url, "release_commit": revision,
            "pdf": pdf_url, "pdf_sha256": tagged_digest[7:],
            "tex": SITE + directory + "source.txt", "bibtex": SITE + directory + "citation.bib",
            "statement": (SITE + directory + "Statement.lean" if number == "002" else
                          f"{PUBLIC}/blob/{tag if edition else revision}/problems/{folder}/Statement.lean"),
            "proof_revision": edition["proof_revision"] if edition else revision,
            "proof": edition["proof_url"] if edition else proof,
            "verification": evidence if edition else receipt,
        }
    html = render_paper(
        title=title, authors=authors, date=date, published=published, abstract=abstract,
        claim=release_claim(tag, summary, repo),
        canonical=SITE + directory, pdf_name=pdf_name,
        release=release_url, proof=proof, folder=folder, tag=tag, version=version,
        revision=tag if edition else revision, edition=edition,
        record=record, evidence=evidence,
        receipt=receipt, identity=identity, focus=focus, repo=repo,
        has_interface="Statement.lean" in paths,
        reader_links=reading_links(folder, tag if edition else revision, paths, current=same_edition and not edition),
        audit_sheet=audit_sheet, reader=reader,
        main_audit=audit, related_records=RELATED_RECORDS.get(number, ()), later_audit=later_audit,
    )
    return {**files, path / "index.html": html.encode("utf-8"), path / pdf_name: pdf}

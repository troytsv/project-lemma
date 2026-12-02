"""Generate proposed losing profiles and the finite kernel obligations for one game."""
import base64
import hashlib
import json
from functools import cache
from pathlib import Path

from emit_domain import emit as emit_domain


def write(path, text):
    path.write_bytes(text.encode("utf-8"))


def roots_for(data):
    a, k, g, last = (data[x] for x in ("a","k","g","last"))
    positive = set()
    for x in range(1,last+g+a+1):
        if any(x == y or x-y in positive for y in range(a,a+k+1)):
            positive.add(x)
    gaps = sorted(set(range(1,g+1))-positive)
    if gaps != data["gaps"] or not all(x in positive for x in range(g+1,g+a+1)):
        raise ValueError("incorrect proposed conductor")
    predecessors = [sum(1<<j for j,d in enumerate(gaps) if i-d in positive) for i in gaps]
    nodes = []
    shared = {}
    def build(masks,i=0):
        if not masks:
            return 0
        if i == len(gaps):
            return 1
        absent,present = [],[]
        bit = 1<<i
        for m in masks:
            (present if m&bit else absent).append(m)
        low,high = build(absent,i+1),build(present,i+1)
        if low == high:
            return low
        desc = (gaps[i],low,high)
        if desc not in shared:
            shared[desc] = len(nodes)+2
            nodes.append(desc)
        return shared[desc]

    @cache
    def ideals(carrier):
        masks = [0]
        for i,pred in enumerate(predecessors):
            if carrier & (1<<i):
                f = pred & carrier
                masks += [m | (1<<i) for m in masks if m&f == f]
        return masks

    roots = [0]*(last+1)
    for x in range(1,last+1):
        if x not in positive:
            continue
        row = data["rows"][x]
        allowed = sum(1<<i for i,d in enumerate(gaps) if (x+d) in positive)
        if int(row["present"]) != allowed:
            raise ValueError(f"incorrect domain at row {x}")
        masks = ideals(allowed)
        bits = base64.b64decode(row["outcomes"],validate=True)
        if len(masks) != len(bits) or any(v>1 for v in bits):
            raise ValueError(f"invalid truth labels at row {x}")
        roots[x] = build([m for m,v in zip(masks,bits) if v==0])
    return nodes,roots


def physical_claims(a,k,m):
    avail = f"IntervalChomp.Available {a} {k}"
    if m is None:
        return [f"IntervalChomp.Spec.SecondWins {a} {k}", f"IntervalChomp.Losing {a} {k} ({avail})"]
    return [f"IntervalChomp.Spec.WinsBy {a} {k} {m}",
            f"{m} ∈ {avail} ∧ IntervalChomp.Losing {a} {k} (IntervalChomp.move {a} {k} ({avail}) {m})"]


def generate_case(data,out,span=24):
    a,k,g,m,last = (data[x] for x in ("a","k","g","early","last"))
    stem = f"Game{a}K{k}"
    packed = f"Packed{a}K{k}"
    domain = f"Domain{a}K{k}"
    ns = "IntervalChomp.Periodic.Symbolic."+stem
    opt = "set_option maxHeartbeats 32000000\nset_option maxRecDepth 30000\n"
    def module(name,imports,body):
        text = "".join(f"import {i}\n" for i in imports)
        write(out/(name+".lean"),f"{text}\nnamespace {ns}\n{opt}\n{body}\nend {ns}\n")
    emit_domain(a,k,g,out/(domain+".lean"))
    nodes,roots = roots_for(data)
    def name(n):
        return ("Bdd.no","Bdd.yes")[n] if n<2 else f"bdd{n}"
    lines = [f"private def {name(n)} : Bdd := .test {d} {name(l)} {name(h)}"
             for n,(d,l,h) in enumerate(nodes,2)]
    lines += ["private def profiles : Array Bdd := #[",",\n".join(map(name,roots)),"]",
              "def profile (x : Nat) : Bdd := (profiles[x]?).getD .no"]
    module(stem+"Data",["PhysicalSymbolic"],"\n".join(lines))
    module(stem+"Core",[domain,stem+"Data","Semantic","FastChomp"],f"""
open {packed}
def fastRow (x : Nat) : Bool :=
  !av {a} {k} x || Fast.checkBits (domainAt x).1 (domainAt x).2 {a} {k} {g} x profile
def RowSegment (lo hi : Nat) : Prop := ∀ x, lo ≤ x → x < hi → fastRow x = true
theorem segment {{lo hi : Nat}} (ok : every (fun n => fastRow (lo+n)) (hi-lo) = true) :
    RowSegment lo hi := by
  intro x hl hh
  have h := every_spec ok (x-lo) (by omega)
  simpa only [show lo+(x-lo)=x by omega] using h
theorem joinSegments {{lo mid hi : Nat}} (p : RowSegment lo mid) (q : RowSegment mid hi) :
    RowSegment lo hi := by
  intro x hl hh
  by_cases h : x < mid
  · exact p x hl h
  · exact q x (by omega) hh
theorem law {{x : Nat}} (ok : fastRow x = true) (hav : x ∈ Available {a} {k}) :
    Semantic.RowLaw {a} {k} {g} x profile := by
  unfold fastRow at ok
  rw [(av_spec (by decide : 0 < {a})).mpr hav] at ok
  simp only [Bool.not_true,Bool.false_or] at ok
  intro C hc
  obtain ⟨j,hj,he⟩ := coverage x hc
  exact Fast.checkBits_spec (by decide) hc hj he ok
""")
    span = min(span,last+1)
    pieces = []
    imports = []
    for lo in range(0,last+1,span):
        hi = min(last+1,lo+span)
        pieces.append("rows"+str(lo))
        shard = stem+"Rows"+str(lo)
        imports.append(shard)
        module(shard,[stem+"Core"],f"theorem {pieces[-1]} : RowSegment {lo} {hi} := segment (by decide +kernel)")
    join = pieces[0]
    for piece in pieces[1:]:
        join=f"(joinSegments {join} {piece})"
    cap = last+1 if m is None else m
    common = f"""
private theorem rows : RowSegment 0 {last+1} := {join}
private theorem conductor : ∀ d, {g} < d → Generated {a} {k} d := by
  apply conductor_of_block (by decide : 0 < {a})
  intro d hlo hhi
  rw [generated_iff_mod_le (by decide : 0 < {a})]
  interval_cases d <;> decide
private theorem openings :
    every (fun x => !av {a} {k} x || !openingLabel {a} {k} {g} x profile) {cap} = true := by decide +kernel
private theorem prior (x : Nat) (hx : x < {cap}) (hav : x ∈ Available {a} {k}) :
    openingLabel {a} {k} {g} x profile = false := by
  have hv := (av_spec (by decide : 0 < {a})).mpr hav
  have h := every_spec openings x hx
  cases he : openingLabel {a} {k} {g} x profile <;> simp [hv,he] at h ⊢
"""
    if m is None:
        l,u,w=data["repeat"]
        end=f"""
private theorem windows : every (fun n => decide (profile ({l}+n) = profile ({u}+n))) {w} = true := by decide +kernel
theorem physical : Losing {a} {k} (Available {a} {k}) := by
  apply Semantic.fromProfiles (g:={g}) (l:={l}) (u:={u}) (profile:=profile)
    (by decide) (by decide) (by decide) conductor
  · intro x hx hav
    exact law (rows x (Nat.zero_le _) hx) hav
  · exact prior
  · intro n hn
    exact of_decide_eq_true (every_spec windows n hn)
theorem verdict : Spec.SecondWins {a} {k} := Spec.secondWins_of_losing (by decide) (by decide) physical
"""
    else:
        end=f"""
theorem verdict : Spec.WinsBy {a} {k} {m} := by
  apply Semantic.winsFromProfiles (g:={g}) (profile:=profile) (by decide) (by decide)
  · exact (av_spec (by decide)).mp (by decide +kernel)
  · exact conductor
  · intro x hx hav
    exact law (rows x (Nat.zero_le _) (by omega)) hav
  · exact prior
  · decide +kernel
theorem physical : {m} ∈ Available {a} {k} ∧ Losing {a} {k} (move {a} {k} (Available {a} {k}) {m}) :=
  (Spec.winsBy_iff_physical (by decide) (by decide)).mp verdict
"""
    module(stem,imports+["FiniteVerdict"],common+end)
    return [domain,stem+"Data",stem+"Core",*imports,stem],{"imports":[stem],"claims":[
        {"id":f"{a}-{k}-{n}","theorem":f"{ns}.{n}","type":t} for n,t in zip(("verdict","physical"),physical_claims(a,k,m))]}

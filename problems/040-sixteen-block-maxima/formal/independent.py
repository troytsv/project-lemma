"""Literal contracts for the sixteen-block conclusion. No source or proof parser."""


def spec():
    # The adjustment uses k mod 27. Capacity 13 is exceptional only once.
    bound = (
        "v ≤ (if k = 13 then 44 else "
        "31 * k / 9 - (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] "
        "then 1 else 0))"
    )
    indexed = (
        "∀ (k v : Nat), 3 ≤ k → "
        "((∃ slots : Fin 16 → Finset (Fin v), "
        "(∀ i : Fin 16, (slots i).card ≤ k) ∧ "
        "∀ a b : Fin v, a ≠ b → ∃ i : Fin 16, a ∈ slots i ∧ b ∈ slots i) ↔ "
        + bound + ")"
    )
    full = (
        "∀ (k v : Nat), 3 ≤ k → k ≤ v → "
        "((∃ blocks : Finset (Finset (Fin v)), blocks.card ≤ 16 ∧ "
        "(∀ U ∈ blocks, U.card = k) ∧ "
        "∀ a b : Fin v, a ≠ b → ∃ U ∈ blocks, a ∈ U ∧ b ∈ U) ↔ "
        + bound + ")"
    )
    # The three exclusions apply even below the conditional 24/7 cutoff.
    excluded = "¬ ((k = 19 ∧ v = 65) ∨ (k = 24 ∧ v = 82) ∨ (k = 40 ∧ v = 137))"
    local = (
        "∀ {k v : Nat} {types : Finset (Finset Nat)} {count : Finset Nat → Nat}, "
        "Capacity16.Weighted k v types count → 3 ≤ k → 41 * k ≤ 12 * v → "
        "7 ≤ (types.filter (fun U => U.card = 4)).card → "
        "(∀ U ∈ types, 4 ≤ U.card) → "
        "(24 * k ≤ 7 * v → "
        "5 * v ≤ 15 * k + 12 * ((4 * k - v) / 3) ∨ "
        "4 * v ≤ 13 * k + 4 * ((4 * k - v) / 3) ∨ "
        "(7 * v = 24 * k ∧ 21 ∣ k)) ∧ "
        + excluded
    )
    claims = [
        {"id": "threshold", "theorem": "Capacity16.threshold", "type": indexed},
        {"id": "design", "theorem": "Capacity16.design", "type": full},
        {"id": "local-bound", "theorem": "Capacity16.local_bound", "type": local},
    ]
    edits = [
        ["threshold", "∀ (k v : Nat)", "Capacity16.LocalBound → ∀ (k v : Nat)"],
        ["threshold", "3 ≤ k →", "3 ≤ k → 0 < v →"],
        ["threshold", "3 ≤ k", "4 ≤ k"],
        ["threshold", "(slots i).card ≤ k", "(slots i).card = k"],
        ["threshold", "a ≠ b", "a = b"],
        ["threshold", "b ∈ slots i", "a ∈ slots i"],
        ["threshold", "↔", "→"],
        ["threshold", "v ≤ (if", "v < (if"],
        ["threshold", "k = 13", "k % 27 = 13"],
        ["threshold", "then 44", "then 43"],
        ["threshold", "31 * k / 9", "31 * (k / 9)"],
        ["threshold", "12, 13, 14", "12, 14"],
        ["design", "k ≤ v →", ""],
        ["design", "blocks.card ≤ 16", "blocks.card = 16"],
        ["design", "U.card = k", "U.card ≤ k"],
        ["design", "a ∈ U ∧ b ∈ U", "a ∈ U ∨ b ∈ U"],
        ["design", "↔", "→"],
        ["local-bound", "41 * k ≤ 12 * v", "41 * k < 12 * v"],
        ["local-bound", "7 ≤ (types.filter", "8 ≤ (types.filter"],
        ["local-bound", "U.card = 4", "U.card ≤ 4"],
        ["local-bound", "24 * k ≤ 7 * v", "24 * k < 7 * v"],
        ["local-bound", "21 ∣ k", "7 ∣ k"],
        ["local-bound", excluded, "(24 * k ≤ 7 * v → " + excluded + ")"],
        ["local-bound", "v = 82", "v = 81"],
    ]
    return claims, edits

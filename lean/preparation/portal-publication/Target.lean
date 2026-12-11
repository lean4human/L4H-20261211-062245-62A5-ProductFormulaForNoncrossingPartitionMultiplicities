import Mathlib

open Finset

-- Source §1: noncrossing set partitions of {1,…,n}; vertices are encoded by `Fin n`
-- (order-isomorphic to {1,…,n}). Standard definition: no a<b<c<d with a,c in one block
-- and b,d in a different block.
def MD.IsNoncrossing {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ π.parts, ∀ C ∈ π.parts, B ≠ C →
    ∀ a ∈ B, ∀ c ∈ B, ∀ b ∈ C, ∀ d ∈ C, ¬ (a < b ∧ b < c ∧ c < d)

-- Source §1: "Draw an arc between successive elements of each block."
def MD.IsArc {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (a b : Fin n) : Prop :=
  a < b ∧ ∃ B ∈ π.parts, a ∈ B ∧ b ∈ B ∧ ∀ x ∈ B, ¬ (a < x ∧ x < b)

-- Source §1: H_i = number of arcs (a,b) active before vertex i, i.e. with a < i ≤ b.
open Classical in
noncomputable def MD.H {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ab => MD.IsArc π ab.1 ab.2 ∧ ab.1 < i ∧ i ≤ ab.2)).card

-- Source §1: ℓ_j = number of vertices i with H_i = j.
open Classical in
noncomputable def MD.ell {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => MD.H π i = j)).card

-- Source §1: rank (starting at one, increasing order of left endpoints) of the left endpoint
-- `a` among the left endpoints of arcs active before vertex `i`.
open Classical in
noncomputable def MD.rank {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i a : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ab => MD.IsArc π ab.1 ab.2 ∧ ab.1 < i ∧ i ≤ ab.2 ∧ ab.1 ≤ a)).card

-- Source §1: g_j = number of vertices i having a predecessor of rank j among active
-- left endpoints.
open Classical in
noncomputable def MD.g {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun i => ∃ a : Fin n, MD.IsArc π a i ∧ MD.rank π i a = j)).card

-- Source §1: p = max_i H_i.
noncomputable def MD.peak {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (MD.H π)

-- Source (1): z(π) = (ℓ_0, g_1, ℓ_1 - g_1, …, g_p, ℓ_p - g_p), last coordinate deleted
-- precisely when it is zero.
noncomputable def MD.z {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : List ℕ :=
  let L := MD.ell π 0 :: (List.range (MD.peak π)).flatMap
    (fun j => [MD.g π (j + 1), MD.ell π (j + 1) - MD.g π (j + 1)])
  if L.getLast? = some 0 then L.dropLast else L

-- Source §1: N(κ) = number of π ∈ NC(n) with z(π) = κ.
noncomputable def MD.Mult (n : ℕ) (κ : List ℕ) : ℕ :=
  Nat.card {π : Finpartition (Finset.univ : Finset (Fin n)) // MD.IsNoncrossing π ∧ MD.z π = κ}

-- Right side of (2): ∏_{i=1}^{m-1} binom(κ_i + κ_{i+1} - 1, κ_{i+1}) (empty product = 1).
def MD.prodFormula (κ : List ℕ) : ℕ :=
  ((κ.zip κ.tail).map (fun x => (x.1 + x.2 - 1).choose x.2)).prod

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ κ : Composition n,
    MD.Mult n κ.blocks = MD.prodFormula κ.blocks ∧ 0 < MD.Mult n κ.blocks

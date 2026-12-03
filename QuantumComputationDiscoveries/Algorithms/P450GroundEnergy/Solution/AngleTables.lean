/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputationSpecs.Algorithms.P450DFTHCData
public import QuantumComputation.Maths.Basis

/-!
# Classical Angle & Alias Lookup Tables

`1 MB`-stack-safe packaging of all classical Givens rotation angles and Robin-Hood / Walker
coherent alias-sampling tables for `P450DFTHCData`, with `decide +kernel`
bridge theorems:

1. **Unified & Group-Factored `13`-Bit Angle Tables**: `leafAngleBits`, `oneBodyAngleBits`,
   `combinedAngleBits` (+ `ℕ`, `Fin (2 ^ 13)`, `BitVec 13`, `basisBits 13`, and `givensLeaf 15`
   bridges to `leafVector` and `oneBodyVector`).
2. **Micro-Batched Turnaround Schedule (`batchSlice`)**: parametric `K`-batching (`K = 19, 12,
   10, 6`) loading turnaround batch `0` (`p = 0 .. K - 1`) once across `G(u)† (±Z_{0,σ}) G(u)`.
3. **Precomputed Robin-Hood / Walker Exact Integer Alias Tables**: `outerAliasTable` (`184` items,
   coin capacity `1024`, sum `188,416`) and `innerAliasTable` (`126 × 30` items, coin capacity
   `512`, sum `15,360`), with exact bin-sum, coin-counting, and sign identities.
-/

@[expose] public section

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OuterWeights
open QuantumComputation.Specs QuantumComputation.Specs.P450

open QuantumComputation.Specs QuantumComputation.Specs.P450

/-! ## Part 1: Bit Reconstruction, `givensLeaf`, and Single-Pass Array Helpers -/

/-- Single-pass indexed sum `∑_{i < xs.length} f (k + i) xs[i]` avoiding repeated `Array.getD` list
walks during `decide +kernel` reduction. -/
def sumWithIdx {α : Type*} (f : ℕ → α → ℕ) : List α → ℕ → ℕ
  | [], _ => 0
  | x :: rest, k => f k x + sumWithIdx f rest (k + 1)

/-- Single-pass indexed universal check `∀ i < xs.length, p (k + i) xs[i]`. -/
def allWithIdx {α : Type*} (p : ℕ → α → Bool) : List α → ℕ → Bool
  | [], _ => true
  | x :: rest, k => p k x && allWithIdx p rest (k + 1)

theorem sumWithIdx_eq_map_finRange {α : Type*} (f : ℕ → α → ℕ) (xs : List α) (k : ℕ) :
    sumWithIdx f xs k =
      ((List.finRange xs.length).map fun i ↦ f (k + i.val) (xs.get i)).sum := by
  induction xs generalizing k with
  | nil => simp [sumWithIdx]
  | cons x rest ih =>
    change f k x + sumWithIdx f rest (k + 1) =
      ((List.finRange (rest.length + 1)).map fun i ↦ f (k + i.val) ((x :: rest).get i)).sum
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih (k + 1)]
    simp only [Fin.val_zero, Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ]
    have hk : k + (i.val + 1) = k + 1 + i.val := by omega
    rw [hk]

theorem sumWithIdx_array_eq_fin_sum {α : Type*} (f : ℕ → α → ℕ) (arr : Array α) (d : α)
    {L : ℕ} (hL : arr.size = L) :
    sumWithIdx f arr.toList 0 = ∑ i : Fin L, f i.val (arr.getD i.val d) := by
  subst hL
  rw [sumWithIdx_eq_map_finRange, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  have hi : i.val < arr.size := i.isLt
  simp only [Nat.zero_add, Array.getD, Array.getInternal, hi, ↓reduceDIte, List.get_eq_getElem]

theorem allWithIdx_getElem {α : Type*} {p : ℕ → α → Bool} {xs : List α} {k : ℕ}
    (hall : allWithIdx p xs k = true) {i : ℕ} (hi : i < xs.length) :
    p (k + i) (xs[i]'hi) = true := by
  induction xs generalizing k i with
  | nil => contradiction
  | cons x rest ih =>
    rw [allWithIdx, Bool.and_eq_true] at hall
    cases i with
    | zero => simpa using hall.1
    | succ i =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have h := ih hall.2 hi'
      have hk : k + (i + 1) = k + 1 + i := by omega
      simpa [hk] using h

theorem allWithIdx_array_getD {α : Type*} {p : ℕ → α → Bool} {arr : Array α}
    (hall : allWithIdx p arr.toList 0 = true) {i : ℕ} (hi : i < arr.size) (d : α) :
    p i (arr.getD i d) = true := by
  simp only [Array.getD, Array.getInternal, hi, ↓reduceDIte, List.get_eq_getElem]
  simpa using allWithIdx_getElem hall hi

/-- Pure-`ℕ` kernel-primitive equivalent of `(fromOffset w).natAbs`. -/
def natAbsOffset (w : ℕ) : ℕ := (16384 - w) + (w - 16384)

theorem natAbsOffset_eq (w : ℕ) : natAbsOffset w = (fromOffset w).natAbs := by
  unfold natAbsOffset fromOffset
  omega

/-! ## Part 2: Unified & Group-Factored `13`-Bit Angle Tables -/

/-- Precomputed coherent alias-sampling row `(alt, keep, sign0, signAlt)` for an `L`-item
distribution with power-of-two integer coin capacity (`1024` for outer, `512` for inner). -/
structure AliasEntry (L : ℕ) where
  /-- Alternate item index selected when `coin ≥ keep`. -/
  alt : Fin L
  /-- Integer threshold strictly below `capacity` (`< 1024` for outer, `< 512` for inner). -/
  keep : ℕ
  /-- Sign bit (`true` iff negative) of primary item `i`. -/
  sign0 : Bool
  /-- Sign bit (`true` iff negative) of alternate item `alt`. -/
  signAlt : Bool
  deriving DecidableEq

/-- Unpack a packed `20`-bit outer alias integer (`capacity = 1024`) at index `i : Fin 184`. -/
def unpackOuterEntry (raw : ℕ) (i : Fin 184) : AliasEntry 184 :=
  { alt := if h : raw % 256 < 184 then ⟨raw % 256, h⟩ else i
    keep := (raw / 256) % 1024
    sign0 := raw.testBit 18
    signAlt := raw.testBit 19 }

/-- Flat fragment index `14 * r + c ∈ Fin 126` for `(r : Fin 9, c : Fin 14)`. -/
abbrev fragFlatIdx (r : Fin 9) (c : Fin 14) : Fin 126 := ⟨14 * r.val + c.val, by omega⟩

/-- Outer item index `58 + 14 * r + c ∈ Fin 184` for two-body fragment `(r, c)`. -/
abbrev outerFragIdx (r : Fin 9) (c : Fin 14) : Fin 184 := ⟨58 + 14 * r.val + c.val, by omega⟩

/-- Outer item index `ℓ ∈ Fin 184` (`0..57`) for one-body eigencomponent `ℓ : Fin 58`. -/
abbrev outerOneBodyIdx (ℓ : Fin 58) : Fin 184 := ⟨ℓ.val, by omega⟩

/-- Exact unsigned integer weight of outer item `x : Fin 184` (`oneBodyWeights` on `0..57`,
`fragmentWeights` on `58..183`). -/
def outerTargetWeight (x : Fin 184) : ℕ :=
  if h : x.val < 58 then
    (fromOffset (oneBodyWeights.getChunk ⟨x.val, h⟩).toNat).natAbs
  else
    (fragmentWeights.getChunk₂ ⟨(x.val - 58) / 14, by omega⟩ ⟨(x.val - 58) % 14, by omega⟩).toNat

/-- Exact unsigned integer weight of inner item `(idx : Fin 126, b : Fin 30)`. -/
def innerTargetWeight (idx : Fin 126) (b : Fin 30) : ℕ :=
  (fromOffset (innerWeights.getChunk₂ idx b).toNat).natAbs

theorem unpackOuterEntry_alt_val (raw : ℕ) (i : Fin 184) :
    (unpackOuterEntry raw i).alt.val = if raw % 256 < 184 then raw % 256 else i.val := by
  unfold unpackOuterEntry
  dsimp only
  split_ifs <;> rfl

/-- Tail-recursive list reversal in CPS so the Lean kernel materializes a literal `List.cons`
spine once instead of re-evaluating `Array.toList #[...]` (`O(n^2)` `Array.push`) per lookup. -/
def revK {α β : Type*} : List α → List α → (List α → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revK xs (x :: acc) k

/-- Force a list spine once in CPS before passing it to `k`; equals `k xs`. -/
def withForcedList {α β : Type*} (xs : List α) (k : List α → β) : β :=
  revK xs [] (fun rev ↦ revK rev [] k)

/-- Pre-unpack `(alt, C - keep)` pairs once per row so bin-sum checks avoid repeated division. -/
def unpackAltPairs (S M C : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | raw :: rest, j =>
    (cond (Nat.blt (raw % S) M) (raw % S) j, C - (raw / S) % C) ::
      unpackAltPairs S M C rest (j + 1)

/-- Sum `rem` across pre-unpacked `(alt, rem)` pairs matching target index `b`. -/
def sumAltPairs (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
    match Nat.beq p.1 b with
    | true => p.2 + sumAltPairs b rest
    | false => sumAltPairs b rest

/-- Proof-free fixed-depth binary radix trie accumulating alternate-branch weights by destination
key, avoiding `Std.TreeMap` proof-term overhead during `decide +kernel` reduction. -/
inductive AltBinTrie where
  /-- Empty subtrie (all bins zero). -/
  | empty : AltBinTrie
  /-- Leaf holding the accumulated bin weight at depth `0`. -/
  | leaf : ℕ → AltBinTrie
  /-- Internal branch splitting on the least-significant remaining key bit. -/
  | branch : AltBinTrie → AltBinTrie → AltBinTrie

/-- Add `weight` to bin `key` in a depth-`d` binary radix trie. -/
def AltBinTrie.add : ℕ → ℕ → ℕ → AltBinTrie → AltBinTrie
  | 0, _, weight, .empty => .leaf weight
  | 0, _, weight, .leaf v => .leaf (v + weight)
  | 0, _, _, .branch l r => .branch l r
  | d + 1, key, weight, .empty =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .branch (AltBinTrie.add d (Nat.shiftRight key 1) weight .empty) .empty
    | false => .branch .empty (AltBinTrie.add d (Nat.shiftRight key 1) weight .empty)
  | _ + 1, _, _, .leaf v => .leaf v
  | d + 1, key, weight, .branch l r =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .branch (AltBinTrie.add d (Nat.shiftRight key 1) weight l) r
    | false => .branch l (AltBinTrie.add d (Nat.shiftRight key 1) weight r)

/-- Look up accumulated weight for `key` in a depth-`d` binary radix trie (`0` if absent). -/
def AltBinTrie.get : ℕ → ℕ → AltBinTrie → ℕ
  | _, _, .empty => 0
  | _, _, .leaf v => v
  | 0, _, .branch _ _ => 0
  | d + 1, key, .branch l r =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => AltBinTrie.get d (Nat.shiftRight key 1) l
    | false => AltBinTrie.get d (Nat.shiftRight key 1) r

/-- Accumulate all `(destination, weight)` pairs into a depth-`d` binary radix trie. -/
def AltBinTrie.ofPairs (d : ℕ) : List (ℕ × ℕ) → AltBinTrie
  | [] => .empty
  | (key, weight) :: rest => (AltBinTrie.ofPairs d rest).add d key weight

/-- Force an `AltBinTrie` spine once in CPS before passing it to `k`; equals `k t`. -/
def withForcedAltBinTrie {β : Type*} (t : AltBinTrie) (k : AltBinTrie → β) : β :=
  match t with
  | .empty => k .empty
  | .leaf v => k (.leaf v)
  | .branch l r =>
    withForcedAltBinTrie l fun l' ↦
    withForcedAltBinTrie r fun r' ↦
    k (.branch l' r')

theorem withForcedAltBinTrie_eq {β : Type*} (t : AltBinTrie) (k : AltBinTrie → β) :
    withForcedAltBinTrie t k = k t := by
  induction t generalizing k with
  | empty => rfl
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp [withForcedAltBinTrie, ihl, ihr]

/-- Depth invariant for `AltBinTrie`: leaves sit at depth `0` and branches at depth `d + 1`. -/
def AltBinTrie.WF : ℕ → AltBinTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .branch _ _ => False
  | d + 1, .branch l r => AltBinTrie.WF d l ∧ AltBinTrie.WF d r

private theorem AltBinTrie.wf_empty (d : ℕ) : AltBinTrie.WF d .empty := by
  cases d <;> trivial

private theorem AltBinTrie.wf_add :
    ∀ (d key weight : ℕ) (t : AltBinTrie),
      AltBinTrie.WF d t → AltBinTrie.WF d (t.add d key weight)
  | 0, _, _, .empty, _ => trivial
  | 0, _, _, .leaf _, _ => trivial
  | 0, _, _, .branch _ _, h => h
  | d + 1, key, weight, .empty, _ => by
    dsimp only [AltBinTrie.add]
    cases Nat.beq (Nat.land key 1) 0
    · exact ⟨AltBinTrie.wf_empty d, AltBinTrie.wf_add d _ _ .empty (AltBinTrie.wf_empty d)⟩
    · exact ⟨AltBinTrie.wf_add d _ _ .empty (AltBinTrie.wf_empty d), AltBinTrie.wf_empty d⟩
  | _ + 1, _, _, .leaf _, h => h
  | d + 1, key, weight, .branch l r, ⟨hl, hr⟩ => by
    dsimp only [AltBinTrie.add]
    cases Nat.beq (Nat.land key 1) 0
    · exact ⟨hl, AltBinTrie.wf_add d _ _ r hr⟩
    · exact ⟨AltBinTrie.wf_add d _ _ l hl, hr⟩

private theorem AltBinTrie.wf_ofPairs (d : ℕ) :
    ∀ pairs : List (ℕ × ℕ), AltBinTrie.WF d (AltBinTrie.ofPairs d pairs)
  | [] => AltBinTrie.wf_empty d
  | (key, weight) :: rest => AltBinTrie.wf_add d key weight _ (AltBinTrie.wf_ofPairs d rest)

private theorem AltBinTrie.get_add :
    ∀ (d key b weight : ℕ) (t : AltBinTrie),
      AltBinTrie.WF d t → key < 2 ^ d → b < 2 ^ d →
      (t.add d key weight).get d b =
        (if key = b then weight else 0) + t.get d b
  | 0, key, b, weight, t, hwf, hk, hb => by
    have hk0 : key = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hk0; subst hb0
    cases t with
    | empty => simp [AltBinTrie.add, AltBinTrie.get]
    | leaf v => simp [AltBinTrie.add, AltBinTrie.get, Nat.add_comm]
    | branch _ _ => exact False.elim hwf
  | d + 1, key, b, weight, t, hwf, hk, hb => by
    have hland : ∀ n : ℕ, Nat.land n 1 = n % 2 := fun n ↦ by
      simp [Nat.and_one_is_mod]
    have hshr : ∀ n : ℕ, Nat.shiftRight n 1 = n / 2 := fun n ↦ by
      simp [Nat.shiftRight_eq_div_pow]
    have hk' : Nat.shiftRight key 1 < 2 ^ d := by rw [hshr]; omega
    have hb' : Nat.shiftRight b 1 < 2 ^ d := by rw [hshr]; omega
    have hkey_eq : key = b ↔
        (Nat.beq (Nat.land key 1) 0 = Nat.beq (Nat.land b 1) 0) ∧
          Nat.shiftRight key 1 = Nat.shiftRight b 1 := by
      rw [hland, hland, hshr, hshr]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hmod, hdiv⟩
        have h1 : key % 2 < 2 := Nat.mod_lt _ (by decide)
        have h2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm : key % 2 = b % 2 := by
          by_cases hk0 : key % 2 = 0 <;> by_cases hb0 : b % 2 = 0
          · omega
          · have htk : Nat.beq (key % 2) 0 = true := Nat.beq_eq.mpr hk0
            have hfb : Nat.beq (b % 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hb0)
            rw [htk, hfb] at hmod; exact Bool.noConfusion hmod
          · have hfk : Nat.beq (key % 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hk0)
            have htb : Nat.beq (b % 2) 0 = true := Nat.beq_eq.mpr hb0
            rw [hfk, htb] at hmod; exact Bool.noConfusion hmod
          · omega
        omega
    have hgetE : AltBinTrie.get d (Nat.shiftRight b 1) .empty = 0 := by cases d <;> rfl
    cases t with
    | empty =>
      dsimp only [AltBinTrie.add]
      cases hkb : Nat.beq (Nat.land key 1) 0 <;> cases hbb : Nat.beq (Nat.land b 1) 0
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, true_and]
        exact (AltBinTrie.get_add d _ _ weight .empty (AltBinTrie.wf_empty d) hk' hb').trans
          (by rw [hgetE])
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, Bool.false_eq_true, false_and, ↓reduceIte,
          Nat.zero_add]
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, Bool.true_eq_false, false_and, ↓reduceIte,
          Nat.zero_add]
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, true_and]
        exact (AltBinTrie.get_add d _ _ weight .empty (AltBinTrie.wf_empty d) hk' hb').trans
          (by rw [hgetE])
    | leaf _ => exact False.elim hwf
    | branch l r =>
      obtain ⟨hl, hr⟩ := hwf
      dsimp only [AltBinTrie.add]
      cases hkb : Nat.beq (Nat.land key 1) 0 <;> cases hbb : Nat.beq (Nat.land b 1) 0
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, true_and]
        exact AltBinTrie.get_add d _ _ _ r hr hk' hb'
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, Bool.false_eq_true, false_and, ↓reduceIte,
          Nat.zero_add]
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, Bool.true_eq_false, false_and, ↓reduceIte,
          Nat.zero_add]
      · simp only [AltBinTrie.get, hbb, hkey_eq, hkb, true_and]
        exact AltBinTrie.get_add d _ _ _ l hl hk' hb'

theorem AltBinTrie.get_ofPairs (d : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ)
    (hpairs : ∀ p ∈ pairs, p.1 < 2 ^ d) (hb : b < 2 ^ d) :
    (AltBinTrie.ofPairs d pairs).get d b = sumAltPairs b pairs := by
  induction pairs with
  | nil => simp [AltBinTrie.ofPairs, AltBinTrie.get, sumAltPairs]
  | cons p ps ih =>
    obtain ⟨key, weight⟩ := p
    have hkey : key < 2 ^ d := hpairs (key, weight) (by simp)
    have hps : ∀ q ∈ ps, q.1 < 2 ^ d := fun q hq ↦ hpairs q (by simp [hq])
    dsimp only [AltBinTrie.ofPairs, sumAltPairs]
    rw [AltBinTrie.get_add d key b weight _ (AltBinTrie.wf_ofPairs d ps) hkey hb, ih hps]
    by_cases h : key = b
    · subst h; simp
    · have hne : Nat.beq key b = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)
      simp [h, hne]

theorem unpackAltPairs_fst_lt (S M C : ℕ) :
    ∀ (xs : List ℕ) (j : ℕ), j + xs.length ≤ M →
      ∀ p ∈ unpackAltPairs S M C xs j, p.1 < M
  | [], _, _, _, hp => by simp [unpackAltPairs] at hp
  | raw :: rest, j, hj, p, hp => by
    simp only [List.length_cons] at hj
    simp only [unpackAltPairs, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · dsimp only
      cases h : Nat.blt (raw % S) M
      · simp; omega
      · simpa using Nat.blt_eq.mp h
    · exact unpackAltPairs_fst_lt S M C rest (j + 1) (by omega) p hrest

/-- Pure-`ℕ` kernel-primitive outer weight for `x < 184`. -/
def outerWeightFast (x : ℕ) : ℕ :=
  cond (Nat.blt x 58)
    (natAbsOffset (oneBodyWeights.extractLsb' (x * 15) 15).toNat)
    (fragmentWeights.extractLsb' ((((x - 58) / 14) * 14 + (x - 58) % 14) * 13) 13).toNat

/-- Alternate-branch coin contribution of packed outer entry `raw` at index `i` to target `x`. -/
def outerAltTerm (x i raw : ℕ) : ℕ :=
  cond (Nat.beq (cond (Nat.blt (raw % 256) 184) (raw % 256) i) x) (1024 - (raw / 256) % 1024) 0

/-- Alternate-branch coin contribution of packed inner entry `raw` at index `j` to target `b`. -/
def innerAltTerm (b j raw : ℕ) : ℕ :=
  cond (Nat.beq (cond (Nat.blt (raw % 32) 30) (raw % 32) j) b) (512 - (raw / 32) % 512) 0

/-- Pure-`ℕ` kernel-primitive lookup of `innerWeights` at row `r` and column `b`. -/
def innerWeightAt (r b : ℕ) : ℕ :=
  (innerWeights.extractLsb' ((r * 30 + b) * 15) 15).toNat

attribute [local irreducible] instDecidableEqAliasEntry oneBodyWeights fragmentWeights
  innerWeights

theorem outerTargetWeight_oneBody (ℓ : Fin 58) :
    outerTargetWeight (outerOneBodyIdx ℓ) =
      (fromOffset (oneBodyWeights.getChunk ℓ).toNat).natAbs := by
  simp [outerTargetWeight, ℓ.isLt]

theorem outerTargetWeight_frag (r : Fin 9) (c : Fin 14) :
    outerTargetWeight (outerFragIdx r c) =
      (fragmentWeights.getChunk₂ r c).toNat := by
  have hlt : ¬ (58 + 14 * r.val + c.val < 58) := by omega
  have hdiv : (58 + 14 * r.val + c.val - 58) / 14 = r.val := by omega
  have hmod : (58 + 14 * r.val + c.val - 58) % 14 = c.val := by omega
  simp only [outerTargetWeight, hlt, ↓reduceDIte]
  congr 1; congr 1 <;> ext <;> assumption

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OuterWeights

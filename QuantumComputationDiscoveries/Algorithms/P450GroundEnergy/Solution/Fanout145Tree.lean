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

public import QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.CleanSimulates

/-!
# Binary Parity-Tree & Gray-Code `8 × 145` Active-Index Fanout Circuits

Provides zero-`T`, zero-`TOFF`, zero-ancilla CNOT fanout schedules computing the parity of `145`
one-hot source wires into an active flag wire and an `8`-bit little-endian index register:

* `fanoutActIdx145TreeCircuit`: `433` CNOTs, `91` logical CNOT layers (binary parity tree with
  uncomputation of intermediate merges; saves `210` CNOTs and `59` layers vs. the `643`-CNOT
  reference fanout).
* `fanoutActIdx145GrayCircuit`: `291` CNOTs, `291` logical CNOT layers (transposed closed Gray-code
  walk; saves `352` CNOTs vs. the `643`-CNOT reference fanout).

Both circuits are proved exact on every computational basis state `ket β` for arbitrary ambient
wire count `n` and arbitrary disjoint registers.
-/

@[expose] public section

namespace QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Lac2Fused184Select

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OneHotSimulates
open scoped BigOperators Circuit.Notation

/-- Computational-basis bit-assignment produced by `fanoutActIdxCircuit` on `ket β`. -/
noncomputable def fanoutActIdxAssign {n : ℕ} (m G : ℕ) (wAct : Wire n) (rIdx : QRegister m n)
    (rOneHot : QRegister G n) (β : BitAssignment n) : BitAssignment n :=
  writeReg (Function.update β wAct (β wAct + ∑ g : Fin G, β (rOneHot g))) rIdx
    (fun i ↦ β (rIdx i) +
      ∑ g : Fin G, if decide (g.val / 2 ^ i.val % 2 = 1) then β (rOneHot g) else 0)

/-- One level of the binary parity tree over `145` one-hot source wires (`0..144`),
pairing each right child `(block * 2^(bit + 1) + 2^bit)` with its left child
`(block * 2^(bit + 1))`. -/
def fanout145TreeLevel (bit : ℕ) : List (ℕ × ℕ) :=
  let half := 2 ^ bit
  ((List.range ((145 + 2 * half - 1) / (2 * half))).map
    fun block ↦ (block * (2 * half) + half, block * (2 * half))).filter fun p ↦ p.1 < 145

/-- `433`-CNOT (`91`-layer) binary parity-tree schedule on `154` logical wires (`0..144` inputs,
`145` active flag, `146..153` little-endian `8`-bit index). Each internal node leaves its parity
in the leftmost source wire; reversing all merges restores every input wire after writing the
outputs. -/
def fanout145TreeSchedule : List (ℕ × ℕ) :=
  let levels := List.range 8
  let build := levels.flatMap fun bit ↦
    (fanout145TreeLevel bit).flatMap fun (right, left) ↦ [(right, 146 + bit), (right, left)]
  build ++ [(0, 145)] ++ (levels.flatMap fanout145TreeLevel).reverse

/-- Reflected Gray segment with top and bottom bits swapped so the segment ends at `1`. -/
def fanout145GraySegment (bits : ℕ) : List ℕ :=
  (List.range (2 ^ bits)).map fun i ↦
    let g := i ^^^ (i >>> 1)
    let swap := ((g >>> (bits - 1)) ^^^ g) &&& 1
    g ^^^ (swap ||| (swap <<< (bits - 1)))

/-- Gray-code leaf visit order covering all `145` one-hot indices `0..144`. -/
def fanout145VisitOrder : List ℕ :=
  fanout145GraySegment 7 ++ (fanout145GraySegment 4).map (fun i ↦ 128 + (i ^^^ 1)) ++ [144]

/-- Toggle the active-flag accumulator by each index bit set in `delta`. -/
def fanout145ToggleBits (delta : ℕ) : List (ℕ × ℕ) :=
  ((List.range 8).filter fun i ↦ delta.testBit i).map fun i ↦ (146 + i, 145)

/-- Transposed closed Gray-code walk accumulating active/index parities through wire `145`. -/
def fanout145TransposedWalk (previous : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => fanout145ToggleBits previous
  | g :: rest =>
    fanout145ToggleBits (previous ^^^ g) ++ (145, g) :: fanout145TransposedWalk g rest

/-- `291`-CNOT Gray-code traversal schedule on `154` logical wires (`0..144` inputs, `145` active
flag, `146..153` little-endian `8`-bit index), obtained by transposing
`fanout145TransposedWalk`. -/
def fanout145GraySchedule : List (ℕ × ℕ) :=
  ((fanout145TransposedWalk 0 fanout145VisitOrder).reverse).map Prod.swap

/-- Validity predicate for a CNOT gate pair on `154` logical wires. -/
def fanout145GateValid (p : ℕ × ℕ) : Bool :=
  decide (p.1 < 154 ∧ p.2 < 154 ∧ p.1 ≠ p.2)

theorem fanout145TreeSchedule_valid :
    fanout145TreeSchedule.length = 433 ∧ fanout145TreeSchedule.all fanout145GateValid = true := by
  decide +kernel

theorem fanout145GraySchedule_valid :
    fanout145GraySchedule.length = 291 ∧ fanout145GraySchedule.all fanout145GateValid = true := by
  decide +kernel

/-- Realize a list of `(control, target)` CNOT index pairs on a `154`-wire register. -/
def cnotSchedule154Circuit {n : ℕ} : List (ℕ × ℕ) → QRegister 154 n → Circuit n
  | [], _ => .identity
  | (c, t) :: rest, r =>
    let gate : Circuit n :=
      if hc : c < 154 then
        if ht : t < 154 then
          if hne : c ≠ t then
            Circuit.CNOT (r ⟨c, hc⟩) (r ⟨t, ht⟩)
              (fun h ↦ hne (congrArg Fin.val (r.wires.injective h)))
          else .identity
        else .identity
      else .identity
    gate ;;ᶜ cnotSchedule154Circuit rest r

@[simp]
theorem count_cnotSchedule154Circuit_t {n : ℕ} :
    ∀ (gates : List (ℕ × ℕ)) (r : QRegister 154 n),
      (cnotSchedule154Circuit gates r).count .T = 0
  | [], _ => rfl
  | (_, _) :: rest, r => by
    dsimp only [cnotSchedule154Circuit]
    split_ifs <;> simp [count_cnotSchedule154Circuit_t rest r]

@[simp]
theorem count_cnotSchedule154Circuit_toff {n : ℕ} :
    ∀ (gates : List (ℕ × ℕ)) (r : QRegister 154 n),
      (cnotSchedule154Circuit gates r).count .TOFF = 0
  | [], _ => rfl
  | (_, _) :: rest, r => by
    dsimp only [cnotSchedule154Circuit]
    split_ifs <;> simp [count_cnotSchedule154Circuit_toff rest r]

theorem count_cnotSchedule154Circuit_cnot {n : ℕ} :
    ∀ (gates : List (ℕ × ℕ)) (r : QRegister 154 n),
      gates.all fanout145GateValid = true →
      (cnotSchedule154Circuit gates r).count .CNOT = gates.length
  | [], _, _ => rfl
  | (c, t) :: rest, r, h => by
    simp only [List.all_cons, Bool.and_eq_true, fanout145GateValid, decide_eq_true_eq] at h
    obtain ⟨⟨hc, ht, hne⟩, hrest⟩ := h
    dsimp only [cnotSchedule154Circuit]
    rw [dite_eq_left hc, dite_eq_left ht, dite_eq_left hne, Circuit.count_seq,
      count_cnotSchedule154Circuit_cnot rest r hrest]
    change 1 + rest.length = rest.length + 1
    omega

/-- Assemble the `145` one-hot source wires (`0..144`), active flag (`145`), and `8`-bit index
register (`146..153`) into a single `154`-wire register. -/
def fanout145Layout {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n) (rOneHot : QRegister 145 n)
    (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) : QRegister 154 n where
  wires :=
    ⟨fun k ↦
      if hk : k.val < 145 then rOneHot ⟨k.val, hk⟩
      else if k.val = 145 then wAct
      else rIdx ⟨k.val - 146, by omega⟩,
     by
      intro a b hab
      dsimp only at hab
      by_cases ha : a.val < 145 <;> by_cases hb : b.val < 145
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h := congrArg (Fin.val (n := 145)) (rOneHot.wires.injective hab)
        dsimp only at h
        exact Fin.ext h
      · simp only [ha, hb, ↓reduceDIte] at hab
        split_ifs at hab with hb145
        · exact absurd hab (hOH_act ⟨a.val, ha⟩)
        · exact absurd hab (hOH_idx ⟨b.val - 146, by omega⟩ ⟨a.val, ha⟩)
      · simp only [ha, hb, ↓reduceDIte] at hab
        split_ifs at hab with ha145
        · exact absurd hab.symm (hOH_act ⟨b.val, hb⟩)
        · exact absurd hab.symm (hOH_idx ⟨a.val - 146, by omega⟩ ⟨b.val, hb⟩)
      · simp only [ha, hb, ↓reduceDIte] at hab
        split_ifs at hab with ha145 hb145 hb145'
        · exact Fin.ext (by omega)
        · exact absurd hab (hActIdx ⟨b.val - 146, by omega⟩)
        · exact absurd hab.symm (hActIdx ⟨a.val - 146, by omega⟩)
        · have h := congrArg (Fin.val (n := 8)) (rIdx.wires.injective hab)
          dsimp only at h
          exact Fin.ext (by omega)⟩

/-- Zero-`T`, zero-`TOFF`, `433`-CNOT (`91`-layer) binary parity-tree fan-out XORing the active
flag and `8`-bit binary index of `rOneHot` into `wAct` and `rIdx`. -/
def fanoutActIdx145TreeCircuit {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n)
    (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) : Circuit n :=
  cnotSchedule154Circuit fanout145TreeSchedule
    (fanout145Layout wAct rIdx rOneHot hOH_act hOH_idx hActIdx)

/-- Zero-`T`, zero-`TOFF`, `291`-CNOT Gray-code fan-out XORing the active flag and `8`-bit binary
index of `rOneHot` into `wAct` and `rIdx`. -/
def fanoutActIdx145GrayCircuit {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n)
    (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) : Circuit n :=
  cnotSchedule154Circuit fanout145GraySchedule
    (fanout145Layout wAct rIdx rOneHot hOH_act hOH_idx hActIdx)

@[simp]
theorem count_fanoutActIdx145TreeCircuit_t {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145TreeCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .T = 0 :=
  count_cnotSchedule154Circuit_t _ _

@[simp]
theorem count_fanoutActIdx145TreeCircuit_toff {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145TreeCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .TOFF = 0 :=
  count_cnotSchedule154Circuit_toff _ _

theorem count_fanoutActIdx145TreeCircuit_cnot {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145TreeCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .CNOT = 433 := by
  rw [fanoutActIdx145TreeCircuit,
    count_cnotSchedule154Circuit_cnot _ _ fanout145TreeSchedule_valid.2,
    fanout145TreeSchedule_valid.1]

@[simp]
theorem count_fanoutActIdx145GrayCircuit_t {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145GrayCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .T = 0 :=
  count_cnotSchedule154Circuit_t _ _

@[simp]
theorem count_fanoutActIdx145GrayCircuit_toff {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145GrayCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .TOFF = 0 :=
  count_cnotSchedule154Circuit_toff _ _

theorem count_fanoutActIdx145GrayCircuit_cnot {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) :
    (fanoutActIdx145GrayCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).count .CNOT = 291 := by
  rw [fanoutActIdx145GrayCircuit,
    count_cnotSchedule154Circuit_cnot _ _ fanout145GraySchedule_valid.2,
    fanout145GraySchedule_valid.1]

/-- Single CNOT step updating a `154`-row `ℕ` XOR-mask table. -/
def symbolicStep154 (rows : Array ℕ) (p : ℕ × ℕ) : Array ℕ :=
  if p.1 < 154 ∧ p.2 < 154 ∧ p.1 ≠ p.2 then
    rows.setIfInBounds p.2 (rows.getD p.2 0 ^^^ rows.getD p.1 0)
  else rows

/-- Initial identity `154`-row XOR-mask table (`row[i] = 2 ^ i`). -/
def symbolicId154 : Array ℕ :=
  Array.ofFn fun i : Fin 154 ↦ 1 <<< i.val

/-- Full `154`-row XOR-mask matrix of a CNOT schedule. -/
def symbolicMap154 (gates : List (ℕ × ℕ)) : Array ℕ :=
  gates.foldl symbolicStep154 symbolicId154

/-- Target XOR-mask bit `(j, k)` for the `8 × 145` active/index fanout on `fanout145Layout`. -/
def fanout145SpecBit (j k : Fin 154) : Bool :=
  if j.val < 145 then decide (k = j)
  else if j.val = 145 then decide (k = j) || decide (k.val < 145)
  else decide (k = j) || (decide (k.val < 145) && decide (k.val / 2 ^ (j.val - 146) % 2 = 1))

/-- Pack a predicate on `Fin 154` into a `154`-bit natural-number mask. -/
def maskOfPred154 (p : Fin 154 → Bool) : ℕ :=
  (List.finRange 154).foldl (fun acc k ↦ if p k then acc ||| (1 <<< k.val) else acc) 0

/-- Target `154`-row XOR-mask table for the `8 × 145` active/index fanout. -/
def fanout145SpecMap : Array ℕ :=
  Array.ofFn fun j : Fin 154 ↦ maskOfPred154 (fanout145SpecBit j)

/-- Apply a `154`-row XOR-mask table to a bit assignment along register `r`. -/
noncomputable def applySymbolicMap154 {n : ℕ} (rows : Array ℕ) (r : QRegister 154 n)
    (β : BitAssignment n) : BitAssignment n :=
  writeReg β r (fun j ↦ ∑ k : Fin 154, if (rows.getD j.val 0).testBit k.val then β (r k) else 0)

private theorem testBit_foldl_or_mask154 (p : Fin 154 → Bool) :
    ∀ (ks : List (Fin 154)) (acc : ℕ) (k : Fin 154),
      (ks.foldl (fun a i ↦ if p i then a ||| (1 <<< i.val) else a) acc).testBit k.val =
        (acc.testBit k.val || (decide (k ∈ ks) && p k))
  | [], acc, k => by simp
  | i :: rest, acc, k => by
    rw [List.foldl_cons, testBit_foldl_or_mask154 p rest]
    by_cases hpi : p i = true
    · simp only [hpi, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik; simp [hpi]
      · have hval : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
        have hne : k ≠ i := Ne.symm hik
        simp [hval, hne]
    · simp only [hpi, Bool.false_eq_true, ↓reduceIte]
      by_cases hik : k = i
      · subst hik; simp [hpi]
      · simp [hik]

private theorem testBit_maskOfPred154 (p : Fin 154 → Bool) (k : Fin 154) :
    (maskOfPred154 p).testBit k.val = p k := by
  simpa [maskOfPred154] using testBit_foldl_or_mask154 p (List.finRange 154) 0 k

private theorem symbolicStep154_size (rows : Array ℕ) (p : ℕ × ℕ) (hsz : rows.size = 154) :
    (symbolicStep154 rows p).size = 154 := by
  unfold symbolicStep154
  split_ifs
  · simpa [Array.size_setIfInBounds] using hsz
  · exact hsz

private theorem applySymbolicMap154_id {n : ℕ} (r : QRegister 154 n) (β : BitAssignment n) :
    applySymbolicMap154 symbolicId154 r β = β := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    dsimp only [applySymbolicMap154]
    rw [writeReg_apply_reg]
    have hrow : symbolicId154.getD j.val 0 = 1 <<< j.val := by
      simp [symbolicId154, Array.getD, j.isLt]
    rw [hrow]
    have hbit : ∀ k : Fin 154, (1 <<< j.val).testBit k.val = decide (j = k) := fun k ↦ by
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff]
    simp_rw [hbit]
    simp [Finset.sum_ite_eq]
  · exact writeReg_apply_of_not_mem _ _ _ _ hw

private theorem applySymbolicMap154_step {n : ℕ} (rows : Array ℕ) (hsz : rows.size = 154)
    (c t : ℕ) (hc : c < 154) (ht : t < 154) (hne : c ≠ t)
    (r : QRegister 154 n) (β : BitAssignment n) :
    Function.update (applySymbolicMap154 rows r β) (r ⟨t, ht⟩)
        (applySymbolicMap154 rows r β (r ⟨t, ht⟩) + applySymbolicMap154 rows r β (r ⟨c, hc⟩)) =
      applySymbolicMap154 (symbolicStep154 rows (c, t)) r β := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    dsimp only [applySymbolicMap154]
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt
      rw [Function.update_self, writeReg_apply_reg, writeReg_apply_reg, writeReg_apply_reg,
        ← Finset.sum_add_distrib]
      have hrow : (symbolicStep154 rows (c, t)).getD t 0 = rows.getD t 0 ^^^ rows.getD c 0 := by
        simp [symbolicStep154, hc, ht, hne, Array.getD, hsz]
      rw [hrow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.testBit_xor]
      cases (rows.getD t 0).testBit k.val <;> cases (rows.getD c 0).testBit k.val <;>
        simp [CharTwo.add_self_eq_zero]
    · have hne_w : r j ≠ r ⟨t, ht⟩ := fun h ↦ hjt (r.wires.injective h)
      have hne_val : j.val ≠ t := fun h ↦ hjt (Fin.ext h)
      rw [Function.update_of_ne hne_w, writeReg_apply_reg, writeReg_apply_reg]
      have hrow : (symbolicStep154 rows (c, t)).getD j.val 0 = rows.getD j.val 0 := by
        simp [symbolicStep154, hc, ht, hne, Array.getD, hsz, j.isLt, Ne.symm hne_val]
      rw [hrow]
  · have hne_w : w ≠ r ⟨t, ht⟩ := fun h ↦ hw ⟨⟨t, ht⟩, h.symm⟩
    rw [Function.update_of_ne hne_w]
    dsimp only [applySymbolicMap154]
    rw [writeReg_apply_of_not_mem _ _ _ _ hw,
      writeReg_apply_of_not_mem _ _ _ _ hw]

private theorem ket_cnotSchedule154Circuit_aux {n : ℕ} (r : QRegister 154 n)
    (β : BitAssignment n) :
    ∀ (gates : List (ℕ × ℕ)) (rows : Array ℕ), rows.size = 154 →
      (cnotSchedule154Circuit gates r).eval.1.mulVec (ket (applySymbolicMap154 rows r β)) =
        ket (applySymbolicMap154 (gates.foldl symbolicStep154 rows) r β)
  | [], rows, _ => by
    dsimp only [cnotSchedule154Circuit, List.foldl]
    rw [Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]
  | (c, t) :: rest, rows, hsz => by
    rw [List.foldl_cons]
    dsimp only [cnotSchedule154Circuit]
    rw [eval_seq_mulVec]
    by_cases hc : c < 154
    · by_cases ht : t < 154
      · by_cases hne : c ≠ t
        · rw [dite_eq_left hc, dite_eq_left ht, dite_eq_left hne, ket_CNOT,
            applySymbolicMap154_step rows hsz c t hc ht hne r β]
          exact ket_cnotSchedule154Circuit_aux r β rest _
            (symbolicStep154_size rows (c, t) hsz)
        · rw [dite_eq_left hc, dite_eq_left ht, dite_eq_right hne, Circuit.eval_identity,
            Submonoid.coe_one, Matrix.one_mulVec]
          have hst : symbolicStep154 rows (c, t) = rows := by simp [symbolicStep154, hne]
          rw [hst]
          exact ket_cnotSchedule154Circuit_aux r β rest rows hsz
      · rw [dite_eq_left hc, dite_eq_right ht, Circuit.eval_identity, Submonoid.coe_one,
          Matrix.one_mulVec]
        have hst : symbolicStep154 rows (c, t) = rows := by simp [symbolicStep154, ht]
        rw [hst]
        exact ket_cnotSchedule154Circuit_aux r β rest rows hsz
    · rw [dite_eq_right hc, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]
      have hst : symbolicStep154 rows (c, t) = rows := by simp [symbolicStep154, hc]
      rw [hst]
      exact ket_cnotSchedule154Circuit_aux r β rest rows hsz

theorem ket_cnotSchedule154Circuit {n : ℕ} (gates : List (ℕ × ℕ)) (r : QRegister 154 n)
    (β : BitAssignment n) :
    (cnotSchedule154Circuit gates r).eval.1.mulVec (ket β) =
      ket (applySymbolicMap154 (symbolicMap154 gates) r β) := by
  have h0 := ket_cnotSchedule154Circuit_aux r β gates symbolicId154 (by simp [symbolicId154])
  rwa [applySymbolicMap154_id] at h0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- 433-gate symbolic XOR-matrix kernel verification
theorem symbolicMap154_treeSchedule :
    symbolicMap154 fanout145TreeSchedule = fanout145SpecMap := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- 291-gate symbolic XOR-matrix kernel verification
theorem symbolicMap154_graySchedule :
    symbolicMap154 fanout145GraySchedule = fanout145SpecMap := by
  decide +kernel

private theorem applySymbolicMap154_fanout145SpecMap {n : ℕ} (wAct : Wire n)
    (rIdx : QRegister 8 n) (rOneHot : QRegister 145 n)
    (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) (β : BitAssignment n) :
    applySymbolicMap154 fanout145SpecMap
        (fanout145Layout wAct rIdx rOneHot hOH_act hOH_idx hActIdx) β =
      fanoutActIdxAssign 8 145 wAct rIdx rOneHot β := by
  set r := fanout145Layout wAct rIdx rOneHot hOH_act hOH_idx hActIdx
  have hrOH : ∀ g : Fin 145, r ⟨g.val, by omega⟩ = rOneHot g := fun g ↦ by
    simp [r, fanout145Layout, g.isLt]
  have hrAct : r ⟨145, by decide⟩ = wAct := by
    simp [r, fanout145Layout]
  have hrIdx : ∀ i : Fin 8, r ⟨146 + i.val, by omega⟩ = rIdx i := fun i ↦ by
    have h1 : ¬ (146 + i.val < 145) := by omega
    have h2 : ¬ (146 + i.val = 145) := by omega
    simp [r, fanout145Layout, h1, h2]
  have hbit : ∀ j k : Fin 154,
      (fanout145SpecMap.getD j.val 0).testBit k.val = fanout145SpecBit j k := fun j k ↦ by
    have hrow : fanout145SpecMap.getD j.val 0 = maskOfPred154 (fanout145SpecBit j) := by
      simp [fanout145SpecMap, Array.getD, j.isLt]
    rw [hrow, testBit_maskOfPred154]
  have hsumOH : ∀ f : Fin 154 → ZMod 2,
      (∑ k : Fin 154, if k.val < 145 then f k else 0) =
        ∑ g : Fin 145, f ⟨g.val, by omega⟩ := fun f ↦ by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun g : Fin 145 ↦ (⟨g.val, by omega⟩ : Fin 154))
      (fun k : Fin 154 ↦ if hk : k.val < 145 then ⟨k.val, hk⟩ else ⟨0, by decide⟩)
      (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun g _ ↦ by simp [g.isLt])
      (fun k hk ↦ by
        have hk' : k.val < 145 := (Finset.mem_filter.mp hk).2
        simp [hk'])
      (fun _ _ ↦ rfl)
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    dsimp only [applySymbolicMap154]
    rw [writeReg_apply_reg]
    simp_rw [hbit j]
    by_cases hj145 : j.val < 145
    · let g : Fin 145 := ⟨j.val, hj145⟩
      have hrj : r j = rOneHot g := by simpa [g] using hrOH g
      have hnotIdx : rOneHot g ∉ Set.range rIdx.wires := fun ⟨i, hi⟩ ↦ hOH_idx i g hi.symm
      simp only [fanout145SpecBit, hj145, ↓reduceIte, decide_eq_true_eq, Finset.sum_ite_eq',
        Finset.mem_univ, hrj, fanoutActIdxAssign]
      rw [writeReg_apply_of_not_mem _ _ _ _ hnotIdx, Function.update_of_ne (hOH_act g)]
    · by_cases hjeq : j.val = 145
      · have hjFin : j = ⟨145, by decide⟩ := Fin.ext hjeq
        subst hjFin
        have hnotIdx : wAct ∉ Set.range rIdx.wires := fun ⟨i, hi⟩ ↦ hActIdx i hi.symm
        rw [hrAct]
        dsimp only [fanoutActIdxAssign]
        rw [writeReg_apply_of_not_mem _ _ _ _ hnotIdx, Function.update_self]
        have hsplit : ∀ k : Fin 154,
            (if fanout145SpecBit ⟨145, by decide⟩ k = true then β (r k) else 0) =
              (if k = ⟨145, by decide⟩ then β (r k) else 0) +
                (if k.val < 145 then β (r k) else 0) := fun k ↦ by
          by_cases hkeq : k = ⟨145, by decide⟩
          · subst hkeq
            simp [fanout145SpecBit]
          · simp only [fanout145SpecBit, show ¬ ((⟨145, by decide⟩ : Fin 154).val < 145) by decide,
              ↓reduceIte, hkeq, decide_false, Bool.false_or, decide_eq_true_eq, zero_add]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hrAct,
          hsumOH (fun k ↦ β (r k))]
        exact congrArg (β wAct + ·) (Finset.sum_congr rfl fun g _ ↦ by rw [hrOH g])
      · obtain ⟨i, hi⟩ : ∃ i : Fin 8, j = ⟨146 + i.val, by have := i.isLt; omega⟩ :=
          ⟨⟨j.val - 146, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        rw [hi, hrIdx i]
        dsimp only [fanoutActIdxAssign]
        rw [writeReg_apply_reg]
        have hsplit : ∀ k : Fin 154,
            (if fanout145SpecBit ⟨146 + i.val, by have := i.isLt; omega⟩ k = true then β (r k)
              else 0) =
              (if k = ⟨146 + i.val, by have := i.isLt; omega⟩ then β (r k) else 0) +
                (if k.val < 145 then
                  if decide (k.val / 2 ^ i.val % 2 = 1) then β (r k) else 0
                else 0) := fun k ↦ by
          have h1 : ¬ (146 + i.val < 145) := by omega
          have h2 : ¬ (146 + i.val = 145) := by omega
          have hsub : 146 + i.val - 146 = i.val := by omega
          by_cases hkeq : k = ⟨146 + i.val, by have := i.isLt; omega⟩
          · subst hkeq
            simp [fanout145SpecBit, h1, h2]
          · simp only [fanout145SpecBit, h1, h2, hsub, ↓reduceIte, hkeq, decide_false,
              Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, zero_add]
            by_cases hk145 : k.val < 145 <;> simp [hk145]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hrIdx i,
          hsumOH (fun k ↦ if decide (k.val / 2 ^ i.val % 2 = 1) then β (r k) else 0)]
        exact congrArg (β (rIdx i) + ·) (Finset.sum_congr rfl fun g _ ↦ by simp [hrOH g])
  · have hnotIdx : w ∉ Set.range rIdx.wires := fun ⟨i, hi⟩ ↦
      hw ⟨⟨146 + i.val, by omega⟩, by rw [hrIdx i, hi]⟩
    have hnotAct : w ≠ wAct := fun h ↦ hw ⟨⟨145, by decide⟩, by rw [hrAct, h]⟩
    dsimp only [applySymbolicMap154, fanoutActIdxAssign]
    rw [writeReg_apply_of_not_mem _ _ _ _ hw,
      writeReg_apply_of_not_mem _ _ _ _ hnotIdx,
      Function.update_of_ne hnotAct]

theorem ket_fanoutActIdx145TreeCircuit {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) (β : BitAssignment n) :
    (fanoutActIdx145TreeCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).eval.1.mulVec (ket β) =
      ket (fanoutActIdxAssign 8 145 wAct rIdx rOneHot β) := by
  rw [fanoutActIdx145TreeCircuit, ket_cnotSchedule154Circuit, symbolicMap154_treeSchedule,
    applySymbolicMap154_fanout145SpecMap]

theorem ket_fanoutActIdx145GrayCircuit {n : ℕ} (wAct : Wire n) (rIdx : QRegister 8 n)
    (rOneHot : QRegister 145 n) (hOH_act : ∀ g : Fin 145, rOneHot g ≠ wAct)
    (hOH_idx : ∀ i : Fin 8, ∀ g : Fin 145, rOneHot g ≠ rIdx i)
    (hActIdx : ∀ i : Fin 8, wAct ≠ rIdx i) (β : BitAssignment n) :
    (fanoutActIdx145GrayCircuit wAct rIdx rOneHot hOH_act hOH_idx hActIdx).eval.1.mulVec (ket β) =
      ket (fanoutActIdxAssign 8 145 wAct rIdx rOneHot β) := by
  rw [fanoutActIdx145GrayCircuit, ket_cnotSchedule154Circuit, symbolicMap154_graySchedule,
    applySymbolicMap154_fanout145SpecMap]

end QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Lac2Fused184Select

import TwinGoldFqt.ExpansionGates

/-! Keep one odd sign away from the common primes. Even positive powers
and target coprimality are deletions, including coincident punctures. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

def liftedRoot (P A u W : K[X]) (p : ℕ) [CharP K p] (hp : p.Prime) : K[X] := by
  classical
  exact if h : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    Classical.choose (AdjoinRoot.mk_surjective (residueShiftRoot K P A u W p hp))
  else 0

def evenHole (e : ℕ) : Prop := 0 < e ∧ e%2 ≠ 1

def firstHole (P T r Z : K[X]) (e : ℕ) : Prop :=
  (P ∣ T ∨ evenHole e) ∧ P ∣ Z-r

def secondHole (P r Z : K[X]) (f : ℕ) : Prop :=
  evenHole f ∧ P ∣ Z-r

def splitHoles (T : K[X]) (r s : K[X] → K[X]) (e f : K[X] → ℕ)
    (i : K[X] × Bool) (Z : K[X]) : Prop :=
  if i.2 then firstHole K i.1 T (r i.1) Z (e i.1) else secondHole K i.1 (s i.1) Z (f i.1)

def holeWeight (x : Prop) [Decidable x] : ℝ := if x then 0 else 1

def hasSign (e f : ℕ) : Prop := e%2 = 1 ∨ f%2 = 1

def signRoot (r s : K[X] → K[X]) (e : K[X] → ℕ) (P : K[X]) :=
  if e P%2 = 1 then r P else s P

local instance localBoxFintype (P : K[X]) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out
local instance localBoxDecidableEq (P : K[X]) : DecidableEq (AdjoinRoot P) := Classical.decEq _

theorem root_power_hole (P r Z : K[X]) [Fact P.Monic] [Fact (Irreducible P)]
    (e : ℕ) :
    (↑(quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (Z-r))^e : ℤ) : ℝ) =
      (if e%2 = 1 then (normLocalCharacter K P (Z-r) : ℝ) else 1) *
        holeWeight (secondHole K P r Z e) := by
  classical
  have hP : P.Monic ∧ Irreducible P := ⟨Fact.out,Fact.out⟩
  unfold normLocalCharacter holeWeight secondHole evenHole
  rw [dite_eq_left hP]
  by_cases h : 0 < e
  · rw [character_positive_power _ _ _ h]
    by_cases hd : P ∣ Z-r
    · have hz := (residue_eq_zero_iff K P _).mpr hd
      by_cases hh : e%2 = 1 <;> simp [hd,h,hz,hh]
    · have hz := mt (residue_eq_zero_iff K P (Z-r)).mp hd
      rw [map_sub] at hz
      by_cases hh : e%2 = 1 <;> simp [hd,h,hz,hh]
  · simp [show e = 0 by omega]

theorem fiber_factor_holes (P Q B u v T W D E Z : K[X]) (p : ℕ) [CharP K p] (hp : p.Prime)
    (hP : P.Monic ∧ Irreducible P)
    (hsep : localExponent K D Q P = 0 ∨ localExponent K E B P = 0) :
    let r := fun R => liftedRoot K R Q u W p hp
    let s := fun R => liftedRoot K R B v W p hp
    let e := localExponent K D Q
    let f := localExponent K E B
    fiberLocalAt K P Q B u v T W D E Z p hp =
      (if hasSign (e P) (f P) then
        (normLocalCharacter K P (Z-signRoot K r s e P) : ℝ) else 1) *
        ∏ i : Bool, holeWeight (splitHoles K T r s e f (P,i) Z) := by
  classical
  intro r s e f
  let : Fact P.Monic := ⟨hP.1⟩
  let : Fact (Irreducible P) := ⟨hP.2⟩
  have hr : AdjoinRoot.mk P (r P) = residueShiftRoot K P Q u W p hp := by
    unfold r liftedRoot
    rw [dite_eq_left hP]
    exact Classical.choose_spec (AdjoinRoot.mk_surjective _)
  have hs : AdjoinRoot.mk P (s P) = residueShiftRoot K P B v W p hp := by
    unfold s liftedRoot
    rw [dite_eq_left hP]
    exact Classical.choose_spec (AdjoinRoot.mk_surjective _)
  have hg : ((if P ∣ T then some (residueShiftRoot K P Q u W p hp) else none) =
      some (AdjoinRoot.mk P Z)) ↔ P ∣ T ∧ P ∣ Z-r P := by
    rw [← residue_eq_zero_iff K P (Z-r P),map_sub,hr,sub_eq_zero]
    split_ifs with h <;> simp [h,eq_comm]
  have hh : holeWeight (P ∣ T ∧ P ∣ Z-r P) * holeWeight (secondHole K P (r P) Z (e P)) =
      holeWeight (firstHole K P T (r P) Z (e P)) := by
    unfold holeWeight secondHole firstHole
    split_ifs <;> norm_num1
    all_goals tauto
  have hout : (if e P%2 = 1 then (normLocalCharacter K P (Z-r P) : ℝ) else 1) *
      (if f P%2 = 1 then (normLocalCharacter K P (Z-s P) : ℝ) else 1) =
      if hasSign (e P) (f P) then (normLocalCharacter K P (Z-signRoot K r s e P) : ℝ) else 1 := by
    change e P = 0 ∨ f P = 0 at hsep
    rcases hsep with h|h <;> simp [hasSign,signRoot,h]
    split_ifs <;> simp_all
  rw [Fintype.prod_bool,← hout]
  change _ = _ * (holeWeight (firstHole K P T (r P) Z (e P)) *
    holeWeight (secondHole K P (s P) Z (f P)))
  rw [← hh]
  unfold fiberLocalAt
  rw [dite_eq_left hP,localWeight,if_congr hg rfl rfl,← hr,← hs,← map_sub,← map_sub]
  change (↑(if P ∣ T ∧ P ∣ Z-r P then 0 else
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (Z-r P)) ^ e P *
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (Z-s P)) ^ f P : ℤ) : ℝ) = _
  rw [apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,Int.cast_mul,
    root_power_hole K P (r P),root_power_hole K P (s P)]
  unfold holeWeight
  split_ifs <;> ring

theorem fiber_local_properties (P Q B u v T W D E : K[X]) (p : ℕ) [CharP K p] (hp : p.Prime)
    (hP : P.Monic ∧ Irreducible P) :
    let w := fun Z => fiberLocalAt K P Q B u v T W D E Z p hp
    (∀ Z, |w Z| ≤ 1) ∧ ∀ Z Y, P ∣ Z-Y → w Z = w Y := by
  classical
  let : Fact P.Monic := ⟨hP.1⟩
  let : Fact (Irreducible P) := ⟨hP.2⟩
  intro w
  constructor
  · intro Z
    unfold w fiberLocalAt
    rw [dite_eq_left hP]
    exact_mod_cast localWeight_abs (AdjoinRoot P) _ _ _ _ _ _
  · intro Z Y h
    have he := (residue_eq_zero_iff K _ _).mpr h
    rw [map_sub,sub_eq_zero] at he
    unfold w fiberLocalAt
    rw [dite_eq_left hP,dite_eq_left hP,he]

#print axioms root_power_hole
#print axioms fiber_factor_holes
#print axioms fiber_local_properties
end
end TwinGoldFqt

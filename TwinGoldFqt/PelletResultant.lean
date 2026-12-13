import TwinGoldFqt.CompleteProduct

/-!
Algebraic core of the Pellet/resultant step, Section 4.
The root enumerations are explicit splitting data. The determinant
argument is proved from the Frobenius permutation of the roots;
constructing that enumeration, its cycle count and the identification
of its square with the base-field discriminant are separate obligations.
-/
namespace TwinGoldFqt

noncomputable section

section Resultants
variable {K L : Type*} [Field K] [Field L]

/-- Roots-product resultant of a monic split polynomial with a
specified enumeration of its roots, with multiplicities. -/
def rootResultant (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (g : Polynomial K) : L :=
  ∏ i, g.eval₂ e (r i)

theorem rootResultant_mul (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (g h : Polynomial K) :
    rootResultant e r (g*h) = rootResultant e r g * rootResultant e r h := by
  unfold rootResultant
  simp only [Polynomial.eval₂_mul,Finset.prod_mul_distrib]

theorem rootResultant_pow (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (g : Polynomial K) (k : ℕ) :
    rootResultant e r (g^k) = rootResultant e r g ^ k := by
  induction k with
  | zero => simp [rootResultant]
  | succ k ih => rw [pow_succ,rootResultant_mul,ih,pow_succ]

theorem rootResultant_ne_zero_of_coprime (e : K →+* L) {n : ℕ}
    (r : Fin n → L) (f g : Polynomial K)
    (hr : ∀ i, f.eval₂ e (r i) = 0) (hc : IsCoprime f g) :
    rootResultant e r g ≠ 0 := by
  classical
  unfold rootResultant
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  intro hz
  obtain ⟨a,b,hab⟩ := hc
  have h := congrArg (Polynomial.eval₂RingHom e (r i)) hab
  change (a*f+b*g).eval₂ e (r i) = (1 : Polynomial K).eval₂ e (r i) at h
  rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_mul,hr i,hz] at h
  simpa using h

/-- Evaluating the Wronskian at a root of f gives A*f'. Taking
products gives exactly the manuscript's numerator/denominator. -/
theorem rootResultant_wronskian (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (f A : Polynomial K) (hr : ∀ i, f.eval₂ e (r i) = 0) :
    rootResultant e r (A*f.derivative-A.derivative*f) =
      rootResultant e r A * rootResultant e r f.derivative := by
  unfold rootResultant
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_mul,hr i,mul_zero,sub_zero]

theorem rootResultant_wronskian_div (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (f A : Polynomial K) (hr : ∀ i, f.eval₂ e (r i) = 0)
    (hc : IsCoprime f A) :
    rootResultant e r f.derivative =
      rootResultant e r (A*f.derivative-A.derivative*f) / rootResultant e r A := by
  have h := rootResultant_ne_zero_of_coprime e r f A hr hc
  rw [rootResultant_wronskian e r f A hr]
  field_simp
  <;> ring

theorem rootResultant_congr_mod (e : K →+* L) {n : ℕ} (r : Fin n → L)
    (g h A : Polynomial K) (hr : ∀ i, A.eval₂ e (r i) = 0)
    (hc : A ∣ g-h) : rootResultant e r g = rootResultant e r h := by
  unfold rootResultant
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨B,hB⟩ := hc
  have hh := congrArg (Polynomial.eval₂RingHom e (r i)) hB
  change (g-h).eval₂ e (r i) = (A*B).eval₂ e (r i) at hh
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_mul,hr i,zero_mul] at hh
  exact sub_eq_zero.mp hh

/-- Swapping two monic root products introduces exactly (-1)^(nm).
The product uses every pair of roots with its multiplicity. -/
theorem root_pair_reciprocity (n m : ℕ) (a : Fin n → L) (b : Fin m → L) :
    (∏ i, ∏ j, (a i-b j)) =
      (-1 : L)^(n*m) * (∏ j, ∏ i, (b j-a i)) := by
  classical
  calc
    _ = ∏ i, ∏ j, ((-1 : L)*(b j-a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = ∏ i, ((-1 : L)^m * ∏ j, (b j-a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_mul_distrib]
      simp
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_comm]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
      rw [Nat.mul_comm m n]

end Resultants

section Pellet
variable {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L]

/-- Frobenius permutes the rows of the Vandermonde matrix. The
hypothesis phi(x)=x^q is the concrete finite-field Frobenius identity.
No discriminant or character identity is assumed here. -/
theorem frobenius_vandermonde (n : ℕ) (r : Fin n → L)
    (phi : L →+* L) (q : ℕ) (hphi : ∀ x, phi x = x^q)
    (sigma : Equiv.Perm (Fin n)) (hs : ∀ i, phi (r i) = r (sigma i)) :
    (Matrix.vandermonde r).det ^ q =
      ((Equiv.Perm.sign sigma : ℤ) : L) * (Matrix.vandermonde r).det := by
  have hm : phi.mapMatrix (Matrix.vandermonde r) =
      (Matrix.vandermonde r).submatrix sigma id := by
    ext i j
    change phi ((r i) ^ (j : ℕ)) = (r (sigma i)) ^ (j : ℕ)
    rw [map_pow,hs]
  rw [← hphi,phi.map_det,hm,Matrix.det_permute]

/-- Euler's criterion turns the determinant sign into the quadratic
character of its square, whenever the square descends to K. This is
the non-repeated-root algebraic step of Pellet's formula.
The equality of the integer sign with (-1)^(n+#prime factors) is
supplied by the root-cycle decomposition, not by an assumed Pellet
identity. -/
theorem pellet_vandermonde_cast (e : K →+* L)
    (n : ℕ) (r : Fin n → L) (hinj : Function.Injective r)
    (phi : L →+* L) (hphi : ∀ x, phi x = x^(Fintype.card K))
    (sigma : Equiv.Perm (Fin n)) (hs : ∀ i, phi (r i) = r (sigma i))
    (hodd : ringChar K ≠ 2) (disc : K)
    (hd : e disc = (Matrix.vandermonde r).det^2) :
    e (quadraticChar K disc : K) = ((Equiv.Perm.sign sigma : ℤ) : L) := by
  let V := (Matrix.vandermonde r).det
  have hV : V ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hp := frobenius_vandermonde n r phi (Fintype.card K) hphi sigma hs
  change V ^ Fintype.card K = _ * V at hp
  have hq := FiniteField.odd_card_of_char_ne_two hodd
  have he : 2*(Fintype.card K/2)+1 = Fintype.card K := by omega
  rw [quadraticChar_eq_pow_of_char_ne_two' hodd,map_pow,hd,← pow_mul]
  change V ^ (2*(Fintype.card K/2)) = _
  apply mul_right_cancel₀ hV
  rw [← pow_succ,he,hp]

end Pellet

#print axioms rootResultant_mul
#print axioms rootResultant_pow
#print axioms rootResultant_ne_zero_of_coprime
#print axioms rootResultant_wronskian
#print axioms rootResultant_wronskian_div
#print axioms rootResultant_congr_mod
#print axioms root_pair_reciprocity
#print axioms frobenius_vandermonde
#print axioms pellet_vandermonde_cast
end
end TwinGoldFqt

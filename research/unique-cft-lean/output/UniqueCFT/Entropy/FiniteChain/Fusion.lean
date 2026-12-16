module

public import UniqueCFT.Entropy.FiniteChain.Erase

/-!
# Matrix averaging across commuting factors

Cycling a single matrix unit through the average proves the trace
identity on a finite factor. Consequently averaging over a larger
factor absorbs the average over any subfactor. The resulting identity
does not depend on a joint diagonal basis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B N : VonNeumannAlgebra H} {m n k : ℕ} (e : Chart A m) (f : Chart B n)

theorem average_commutes (hab : Apart A B) (ρ : Form H) :
    e.average (f.average ρ) = f.average (e.average ρ) := by
  apply LinearMap.ext
  intro X
  change f.average ρ (e.erase X) = _
  rw [f.average_apply, f.average_apply]
  have h (i j : Fin n) := hab.symm (f.unit_mem i j)
  have he (i j : Fin n) :
      e.average ρ (f.unit i j * X * f.unit j i) = ρ (f.unit i j * e.erase X * f.unit j i) := by
    change ρ (e.erase _) = _
    rw [e.erase_mul _ (h j i), e.mul_erase (h i j)]
  simp only [he]

private theorem cycle_unit (ρ : Form H) (a b : Fin m) (X : H →L[ℂ] H) :
    e.average ρ (e.unit a b * X) = e.average ρ (X * e.unit a b) := by
  rw [e.average_apply, e.average_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [← mul_assoc (e.unit i a), e.unit_mul, ite_eq_left rfl, ← mul_assoc (e.unit i b),
      mul_assoc (e.unit i b * X), e.unit_mul a b b i, ite_eq_left rfl]
  · intro j _ h
    rw [← mul_assoc, mul_assoc, e.unit_mul a b j i, ite_eq_right h.symm, mul_zero, map_zero]
  · simp
  · intro j _ h
    rw [← mul_assoc, e.unit_mul, ite_eq_right h, zero_mul, zero_mul, map_zero]
  · simp

theorem average_cycle (ρ : Form H) {Y : H →L[ℂ] H} (hY : Y ∈ A) (X : H →L[ℂ] H) :
    e.average ρ (Y * X) = e.average ρ (X * Y) := by
  obtain ⟨a, ha⟩ := e.surjective ⟨Y,hY⟩
  have he : e.rep a = Y := congrArg (fun z : A.toStarSubalgebra => z.val) ha
  rw [← he, Matrix.matrix_eq_sum_single a, map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single i j (a i j) = a i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
  exact congrArg (a i j • ·) (e.cycle_unit ρ i j X)

theorem average_absorb (g : Chart N k) (ha : A ≤ N) (hm : m ≠ 0) (ρ : Form H) :
    e.average (g.average ρ) = g.average ρ := by
  apply LinearMap.ext
  intro X
  have h (i j : Fin m) : g.average ρ (e.unit i j * X * e.unit j i) =
      g.average ρ (X * e.unit j j) := by
    rw [mul_assoc, g.average_cycle ρ (ha (e.unit_mem i j)), mul_assoc, e.unit_mul,
      ite_eq_left rfl]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [e.average_apply]
  have hx : ∑ j, g.average ρ (X * e.unit j j) = g.average ρ X := by
    rw [← map_sum, ← Finset.mul_sum, e.sum_diag, mul_one]
  simp only [h, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm']

theorem erase_in_partner {X : H →L[ℂ] H} (hab : Apart A B) (hx : X ∈ B.commutant) :
    e.erase X ∈ B.commutant := by
  rw [erase]
  exact B.commutant.toStarSubalgebra.smul_mem
    (sum_mem fun i _ => sum_mem fun j _ => mul_mem
      (mul_mem (hab (e.unit_mem i j)) hx) (hab (e.unit_mem j i))) _

theorem average_fusion (g : Chart (join A B) k) (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hab : Apart A B) (ρ : Form H) :
    g.average ρ = f.average (e.average ρ) := by
  have he : f.average (e.average (g.average ρ)) = g.average ρ := by
    rw [e.average_absorb g (le_join_left _ _) hm, f.average_absorb g (le_join_right _ _) hn]
  rw [← he]
  apply LinearMap.ext
  intro X
  have h : e.erase (f.erase X) ∈ (join A B).commutant := by
    rw [commutant_join]
    exact ⟨e.erase_commutes _, e.erase_in_partner hab (f.erase_commutes _)⟩
  exact congrArg ρ (g.erase_fixed hk h)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end

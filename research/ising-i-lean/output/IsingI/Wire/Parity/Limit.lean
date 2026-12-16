module

public import IsingI.Ordinary.Magnetization

/-! Expansion of two finite fields with independent signs. The parity classes
on the two sets must agree, even when the sets intersect. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent BoxHit Filter
open scoped Topology

variable {V : Type} [DecidableEq V]

/-- The two equal-parity sectors of the zero-field source expansion. -/
def sector (Z : Source V → ℝ) (W U : Finset V) (b : ZMod 2) : ℝ :=
  ∑ S ∈ subs W b, ∑ T ∈ subs U b, Z (src S + src T)

omit [DecidableEq V] in
private theorem sum_powerset (W : Finset V) (f : Finset V → ℝ) :
    ∑ S ∈ W.powerset, f S = (∑ S ∈ subs W 0, f S) + ∑ S ∈ subs W 1, f S := by
  have h : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  simpa only [subs, h] using
    (Finset.sum_filter_add_sum_filter_not W.powerset
      (fun S => (S.card : ZMod 2) = 0) f).symm

private theorem sign_pow {c : ℝ} (hc : c = 1 ∨ c = -1) {n : ℕ} :
    c ^ n = if (n : ZMod 2) = 0 then 1 else c := by
  simp only [ZMod.natCast_eq_zero_iff_even]
  rcases hc with rfl | rfl
  · simp
  · split
    · exact Even.neg_one_pow ‹_›
    · exact (Nat.not_even_iff_odd.mp ‹_›).neg_one_pow

variable [Fintype V]

private theorem sum_sector (Z : Source V → ℝ)
    (hodd : ∀ p : Source V, (∑ i, p i) ≠ 0 → Z p = 0)
    (W U : Finset V) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    (∑ S ∈ W.powerset, ∑ T ∈ U.powerset, c ^ T.card * Z (src S + src T)) =
      sector Z W U 0 + c * sector Z W U 1 := by
  have inner (b : ZMod 2) (S : Finset V) (hs : S ∈ subs W b) :
      (∑ T ∈ U.powerset, c ^ T.card * Z (src S + src T)) =
        (if b = 0 then 1 else c) * ∑ T ∈ subs U b, Z (src S + src T) := by
    rw [Finset.mul_sum, subs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases ht : (T.card : ZMod 2) = b
    · rw [ite_eq_left ht, sign_pow hc, ht]
    · have hz : Z (src S + src T) = 0 := by
        apply hodd
        rw [show (∑ i, (src S + src T) i) = b + (T.card : ZMod 2) by
          simp only [Pi.add_apply, Finset.sum_add_distrib, sum_wire_src, (mem_subs.mp hs).2]]
        exact fun he => ht (add_left_cancel (he.trans (CharTwo.add_self_eq_zero b).symm))
      rw [ite_eq_right ht, hz, mul_zero]
  rw [sum_powerset W, sector, sector, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun S hs => by simpa using inner 0 S hs
  · exact Finset.sum_congr rfl fun S hs => by simpa using inner 1 S hs

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem sum_expansion (g : Graph V E) (D W U : Finset V) (c : ℝ) :
    (∑ σ, DSS.mass (ordinaryCoupling g D) 0 σ * (∏ i ∈ W, (1 + DSS.sgn (σ i))) *
      (∏ j ∈ U, (1 + c * DSS.sgn (σ j)))) =
      (2 : ℝ)^Fintype.card V *
        ∑ S ∈ W.powerset, ∑ T ∈ U.powerset, c ^ T.card * g.Z D (src S + src T) := by
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := W.powerset) (t := U.powerset)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_left_comm ((2 : ℝ)^Fintype.card V), ← sum_source_pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem sum_field (W : Finset V) (t c : ℝ) (σ : V → Bool) :
    (∑ i, (c • ordinaryField t W) i * DSS.sgn (σ i)) =
      ∑ i ∈ W, t * (c * DSS.sgn (σ i)) := by
  simp only [Pi.smul_apply, smul_eq_mul, ordinaryField, mul_ite, ite_mul, mul_zero, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Renormalization by a factor for every field occurrence. Sites in the
intersection of the two sets contribute two factors. -/
def scale (W U : Finset V) (t : ℝ) : ℝ :=
  (2 * Real.exp (-t)) ^ W.card * (2 * Real.exp (-t)) ^ U.card

/-- The equal-sign partition function adds the even and odd sectors.
For opposite signs their difference survives. -/
theorem tendsto_scaledPart (g : Graph V E) (D W U : Finset V) (c : ℝ)
    (hc : c = 1 ∨ c = -1) :
    Tendsto (fun t : ℝ => scale W U t * DSS.part (ordinaryCoupling g D)
      (ordinaryField t W + c • ordinaryField t U)) atTop
      (𝓝 ((2 : ℝ)^Fintype.card V *
        (sector (g.Z D) W U 0 + c * sector (g.Z D) W U 1))) := by
  rw [← sum_sector (g.Z D) (Z_zero_of_odd g D) W U hc, ← sum_expansion]
  have hW (σ : V → Bool) := tendsto_scaledField W σ 1 (Or.inl rfl)
  simp only [one_mul] at hW
  have h := tendsto_finsetSum Finset.univ fun (σ : V → Bool) _ =>
    ((hW σ).const_mul (DSS.mass (ordinaryCoupling g D) 0 σ)).mul (tendsto_scaledField U σ c hc)
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [DSS.part, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
  have hw := sum_field W t 1 σ
  simp only [one_smul, one_mul] at hw
  rw [DSS.mass_field_add, sum_field, show DSS.mass (ordinaryCoupling g D) (ordinaryField t W) σ =
      DSS.mass (ordinaryCoupling g D) 0 σ * Real.exp (∑ i ∈ W, t * DSS.sgn (σ i)) by
    simpa only [zero_add, hw] using DSS.mass_field_add (ordinaryCoupling g D) 0
      (ordinaryField t W) σ]
  unfold scale
  ring

end IsingI.Wire
end

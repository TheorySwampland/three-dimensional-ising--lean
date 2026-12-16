module

public import IsingI.Barrier.GKS
public import NonGaussianQFT.Deletion.DSSFieldUpdate

/-! A local upper comparison for finite Ising magnetizations. Pinning a
vertex to plus transfers its incident couplings to the remaining fields. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

theorem mean_le_pinMean_plus {V : Type*} [Fintype V] {K : V → V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (g : V → ℝ) (v x : V) :
    mean K g x ≤ pinMean K g v true x := by
  rw [mean_split K g v x, div_le_iff₀ (part_pos K g), part_split K g v]
  calc
    _ ≤ pinPart K g v true * pinMean K g v true x +
        pinPart K g v false * pinMean K g v true x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pinMean_mono K hK g v x)
        (pinPart_pos K g v false).le)
    _ = _ := by ring

/-- Keep a specified subset of the vertices and embed it into a second
ferromagnet. Its field must dominate the original interior field plus
the total incident coupling to the omitted vertices. -/
theorem mean_le_of_pin_exterior {V : Type*} [Fintype V] {W : Type*} [Fintype W]
    {J : W → W → ℝ} {h : W → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h)
    {K : V → V → ℝ} {g : V → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hg : 0 ≤ g)
    (I : V → Prop) [DecidablePred I] (e : ∀ i, I i → W)
    (hinj : ∀ i j hi hj, e i hi = e j hj → i = j)
    (hpair : ∀ i j hi hj, K i j ≤ J (e i hi) (e j hj))
    (hfield : ∀ i hi, g i + (∑ j, if I j then 0 else K j i + K i j) ≤ h (e i hi))
    (x : V) (hx : I x) : mean K g x ≤ mean J h (e x hx) := by
  generalize hcard : Fintype.card V = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    classical
    by_cases hall : ∀ i, I i
    · let b : V ↪ W := {
        toFun i := e i (hall i)
        inj' i j := hinj i j (hall i) (hall j) }
      refine Barrier.mean_le_of_embedding b hK hJ hg hh
        (fun i j => hpair i j (hall i) (hall j)) ?_ x
      intro i
      change g i ≤ h (e i (hall i))
      simpa [hall] using hfield i (hall i)
    obtain ⟨v, hv⟩ := not_forall.mp hall
    have hxv : x ≠ v := fun he => hv (he ▸ hx)
    have hsmall : Fintype.card {i : V // i ≠ v} < m := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (x := v) (by simp)
    refine (mean_le_pinMean_plus hK g v x).trans ?_
    rw [pinMean_other _ _ _ _ _ hxv]
    have hg' : 0 ≤ removedField K g v true := by
      intro i
      simp only [removedField, sgn, ↓reduceIte, mul_one, Pi.zero_apply]
      exact add_nonneg (hg i.val) (add_nonneg (hK _ _) (hK _ _))
    refine ih _ hsmall (K := removedCoupling K v) (g := removedField K g v true)
      (fun i j => hK i.val j.val) hg' (fun i => I i.val) (fun i hi => e i.val hi)
      (fun i j hi hj he => Subtype.ext (hinj i.val j.val hi hj he))
      (fun i j hi hj => hpair i.val j.val hi hj) ?_ ⟨x, hxv⟩ hx rfl
    intro i hi
    have he := hfield i.val hi
    rw [sum_remove v] at he
    simpa only [removedCoupling, removedField, sgn, hv, ↓reduceIte, mul_one, add_assoc] using he

end IsingI
end

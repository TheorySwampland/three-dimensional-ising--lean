module

public import UniqueCFT.Entropy.Planar.Dual.Recognition

/-! Totality of window readings applied after the update lets us
recognize the algebra from all its compressed matrix entries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter Set

variable {α : Type*} {m n v : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q : α → ℝ}
    (h : Correction m n μ q) (hv : v ≤ m)
    (hj : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ)

theorem exterior_commutes {D : Op (Space m μ)} (hd : D ∈ readings m n μ) :
    D ∈ (h.stage v).commutant := by
  rw [stage, VonNeumannAlgebra.commutant_commutant]
  apply mem_dual.mpr
  intro y hy
  have hy' : y ∈ insert h.op (readings m v μ) := by
    rcases hy with hy | hy
    · exact hy
    · have hsy : IsSelfAdjoint (star y) := by
        rcases (show star y ∈ insert h.op (readings m v μ) from hy) with he | he
        · rw [he]; exact h.selfAdjoint
        · exact readings_selfAdjoint _ he
      have he : star y = y := hsy.star_eq.symm.trans (star_star _)
      exact he ▸ (show star y ∈ insert h.op (readings m v μ) from hy)
  rcases hy' with rfl | hy'
  · exact (h.commutes le_rfl hd).symm.eq
  · exact (readings_commute _ hy' _ hd).eq

include hv hj

theorem annihilator_readings {T : Op (Space m μ)}
    (ht : ∀ y ∈ readings m v μ, T * y * h.op = 0) : T = 0 := by
  have he : T * h.root.op = 0 := by
    rw [sup_comm] at hj
    have he := JointEvents.of_lpMeas hj (Fact.out : m ≤ m₀)
    apply ContinuousLinearMap.ext
    intro x
    apply he.operator_zero_readings le_rfl h.sub hv _ (lpMeas.aestronglyMeasurable x)
    intro z hz d hd
    have hc : Commute h.root.op d :=
      readings_commute _ (show h.root.op ∈ readings m m μ from
        ⟨_, h.root, h.root.measurable, rfl⟩) _ hd
    change T ((h.root.op * d) z) = 0
    rw [hc.eq]
    calc
      _ = (T * d * h.op) (h.root.op z) :=
        congrArg (fun y => T (d y)) (h.fixes hz).symm
      _ = 0 := by rw [ht d hd]; rfl
  calc
    T = T * (h.root.op * h.inverse.op) := by rw [h.root_inverse, mul_one]
    _ = 0 := by rw [← mul_assoc, he, zero_mul]

theorem commutes_of_compressed {Y X : Op (Space m μ)}
    (hy : ∀ d ∈ readings m v μ, Commute d Y)
    (hx : ∀ d ∈ readings m v μ, Commute d X)
    (hY : Commute h.op Y) (hc : Commute Y (X * h.op)) : Commute Y X := by
  have he : (Y * X - X * Y) * h.op = 0 := by
    rw [sub_mul, mul_assoc, mul_assoc, ← hY.eq, ← mul_assoc X, ← hc.eq, sub_self]
  apply sub_eq_zero.mp
  apply h.annihilator_readings hv hj
  intro d hd
  have hcomm := ((hy d hd).mul_right (hx d hd)).sub_right ((hx d hd).mul_right (hy d hd))
  rw [← hcomm.eq, mul_assoc, he, mul_zero]

theorem mem_stage_of_compressed {T : Op (Space m μ)}
    (ht : ∀ a ∈ readings m v μ, ∀ b ∈ readings m v μ,
      h.op * a * T * (b * h.op) ∈ h.stage v) : T ∈ h.stage v := by
  rw [← VonNeumannAlgebra.commutant_commutant (h.stage v)]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro D hD
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hD
  apply sub_eq_zero.mp
  apply h.annihilator_readings hv hj
  intro b hb
  apply star_eq_zero.mp
  apply h.annihilator_readings hv hj
  intro a ha
  apply star_eq_zero.mp
  rw [star_mul, star_mul, star_star, h.selfAdjoint.star_eq,
    (readings_selfAdjoint _ ha).star_eq]
  let L := h.op * a
  let R := b * h.op
  have hL : L * D = D * L := hc L (mul_mem h.mem_stage (h.reading_mem ha))
  have hR : R * D = D * R := hc R (mul_mem (h.reading_mem hb) h.mem_stage)
  have hT : L * T * R * D = D * (L * T * R) := hc _ (ht _ ha _ hb)
  rw [← mul_assoc, mul_assoc (D * T - T * D)]
  change L * ((D * T - T * D) * R) = 0
  rw [sub_mul, mul_sub, sub_eq_zero]
  calc
    _ = (L * D) * T * R := by simp only [mul_assoc]
    _ = D * (L * T * R) := by rw [hL]; simp only [mul_assoc]
    _ = L * T * R * D := hT.symm
    _ = L * T * (D * R) := by rw [← hR, mul_assoc (L * T)]
    _ = _ := by simp only [mul_assoc]

end UniqueCFT.Entropy.Planar.Correction
end

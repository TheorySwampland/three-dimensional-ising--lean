module

public import UniqueCFT.Conformal.Domain.EnergyScale

/-! Energy bounds for fields from one heat estimate. At the endpoint
needed by the weak Ward bracket it suffices to sum dyadic differences,
so no fractional-power functional calculus is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {S : Heat U} {β C : ℝ} {x : E}

namespace HeatField

variable (A : HeatField S β C)

theorem cauchy (hC : 0 ≤ C) (hβ : β < 1) (hx : x ∈ U.generatorDomain) :
    CauchySeq (fun n => A.value (scale n) x) :=
  cauchySeq_of_le_geometric _ _ (gain_lt hβ) (A.increment hC hβ hx)

theorem norm_limit (hC : 0 ≤ C) (hβ : β < 1) (hx : x ∈ U.generatorDomain)
    {y : E} (hy : Tendsto (fun n => A.value (scale n) x) atTop (𝓝 y)) :
    ‖y‖ ≤ C * ‖x‖ + C / (1 - gain β) * ‖energy U x‖ := by
  have hd := dist_le_of_le_geometric_of_tendsto₀ _ _ (gain_lt hβ) (A.increment hC hβ hx) hy
  have hb : ‖A.value (scale 0) x‖ ≤ C * ‖x‖ := by
    simpa only [scale, pow_zero, Real.one_rpow, mul_one] using A.bound _ (scale_mem 0) x
  rw [dist_comm, dist_eq_norm] at hd
  rw [div_mul_eq_mul_div]
  linarith only [hb, hd, norm_sub_norm_le y (A.value (scale 0) x)]

/-- This explicit constant works for every field with the same heat estimate. -/
def cost (β C : ℝ) := C + C / (1 - gain β)

theorem cost_nonneg (hC : 0 ≤ C) (hβ : β < 1) : 0 ≤ cost β C :=
  add_nonneg hC (div_nonneg hC (sub_nonneg.mpr (gain_lt hβ).le))

theorem norm_sub_limit (hC : 0 ≤ C) (hβ : β < 1) (hx : x ∈ U.generatorDomain)
    {y : E} (hy : y ∈ U.generatorDomain) {a b : E}
    (ha : Tendsto (fun n => A.value (scale n) x) atTop (𝓝 a))
    (hb : Tendsto (fun n => A.value (scale n) y) atTop (𝓝 b)) :
    ‖a - b‖ ≤ cost β C * (‖x - y‖ + ‖energy U x - energy U y‖) := by
  have hsub : x - y ∈ U.generatorDomain := by
    rw [← U.generatorDomainSubmodule_carrier] at hx hy ⊢
    exact U.generatorDomainSubmodule.sub_mem hx hy
  have ht : Tendsto (fun n => A.value (scale n) (x - y)) atTop (𝓝 (a - b)) :=
    (ha.sub hb).congr fun n => (A.sub _ (scale_mem n) x y).symm
  refine (A.norm_limit hC hβ hsub ht).trans ?_
  rw [energy_sub U hx hy, cost, add_mul]
  have hz := div_nonneg hC (sub_nonneg.mpr (gain_lt hβ).le)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hz)

/-- The existing field has the energy estimate as soon as it realizes
the strongly convergent heat approximations. -/
theorem bound_of_limit (hC : 0 ≤ C) (hβ : β < 1) {F : E → E}
    (hf : ∀ x ∈ U.generatorDomain,
      Tendsto (fun n => A.value (scale n) x) atTop (𝓝 (F x))) :
    EnergyBound U.generatorDomain (energy U) F :=
  ⟨cost β C, fun _ hx _ hy => A.norm_sub_limit hC hβ hx hy (hf _ hx) (hf _ hy)⟩

/-- A closed extension automatically contains the Hamiltonian domain
and agrees with the limit there. -/
theorem limit_of_closed (hC : 0 ≤ C) (hβ : β < 1)
    {D : Set E} {F : E → E} (hd : IsClosed ((fun x => (x, F x)) '' D))
    (hreg : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, S.T t x ∈ D ∧ F (S.T t x) = A.value t x)
    (hx : x ∈ U.generatorDomain) :
    x ∈ D ∧ Tendsto (fun n => A.value (scale n) x) atTop (𝓝 (F x)) := by
  have ht : Tendsto (fun n => S.T (scale n) x) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := scale_tendsto.mul_const ‖energy U x‖
    rw [zero_mul] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [norm_sub_rev]
      exact S.sub_le (scale_mem n).1.le hx) h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (A.cauchy hC hβ hx)
  have hg : (x, y) ∈ (fun x => (x, F x)) '' D := by
    apply hd.mem_of_tendsto (ht.prodMk_nhds hy)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨h₁, h₂⟩ := hreg _ (scale_mem n) x
    exact ⟨_, h₁, Prod.ext rfl h₂⟩
  obtain ⟨z, hz, he⟩ := hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨hz, hy⟩

end HeatField

/-- A closed linear operator satisfying the local heat estimate has the
energy bound on the full Hamiltonian domain. -/
theorem energy_of_closed_heat {D : Set E} {F : E → E}
    (hd : IsClosed ((fun x => (x, F x)) '' D))
    (hsub : ∀ x ∈ D, ∀ y ∈ D, F (x - y) = F x - F y)
    (hC : 0 ≤ C) (hβ : β < 1)
    (hheat : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, S.T t x ∈ D ∧
      ‖F (S.T t x)‖ ≤ C * t ^ (-β) * ‖x‖) :
    U.generatorDomain ⊆ D ∧ EnergyBound U.generatorDomain (energy U) F := by
  let A : HeatField S β C := {
    value := fun t x => F (S.T t x)
    sub := fun t ht x y => by
      rw [map_sub, hsub _ (hheat t ht x).1 _ (hheat t ht y).1]
    step := fun t ht _ x => by rw [S.add t t ht.le ht.le]
    bound := fun t ht x => (hheat _ ht x).2 }
  have hm (x : E) (hx : x ∈ U.generatorDomain) :=
    A.limit_of_closed hC hβ hd (fun t ht y => ⟨(hheat t ht y).1, rfl⟩) hx
  exact ⟨fun x hx => (hm x hx).1, A.bound_of_limit hC hβ fun x hx => (hm x hx).2⟩

end UniqueCFT.Diamond.Domain
end

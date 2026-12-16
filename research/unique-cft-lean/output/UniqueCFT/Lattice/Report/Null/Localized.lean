module

public import UniqueCFT.Lattice.Report.Null.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The real space of rapidly localized readings. The seminorm tests
are evaluations and differences between two tables which agree on a
central box. No choice of a series decomposition enters the space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter
open scoped Classical Topology

inductive Probe (A : Type) where
  | point (x : Site → A)
  | variation (m : ℕ) (x y : Site → A) (same : ∀ i ∈ box m, x i = y i)

namespace Probe

variable {A : Type}

def weight : Probe A → ℝ
  | point _ => 1
  | variation m _ _ _ => 1+(m:ℝ)

theorem positive (z : Probe A) : 0 < z.weight := by
  cases z <;> simp [weight]; positivity

def value (x : Site → A) : ((Site → A) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x

def read : Probe A → ((Site → A) → ℝ) →ₗ[ℝ] ℝ
  | point x => value x
  | variation _ x y _ => value x - value y

@[simp] theorem point_apply (x : Site → A) (f : (Site → A) → ℝ) :
    (point x).read f = f x := rfl

@[simp] theorem variation_apply (m : ℕ) (x y : Site → A)
    (h : ∀ i ∈ box m, x i = y i) (f : (Site → A) → ℝ) :
    (variation m x y h).read f = f x - f y := rfl

end Probe

def localized (A : Type) : Submodule ℝ ((Site → A) → ℝ) where
  carrier := {f | ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Probe A, z.weight^p * |z.read f| ≤ C}
  zero_mem' := by
    intro p
    exact ⟨0,le_rfl,fun _ => by simp⟩
  add_mem' := by
    intro f g hf hg p
    obtain ⟨C,hC,hf'⟩ := hf p
    obtain ⟨D,hD,hg'⟩ := hg p
    refine ⟨C+D,add_nonneg hC hD,fun z => ?_⟩
    rw [map_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg z.positive.le _)).trans ?_
    rw [mul_add]
    exact add_le_add (hf' z) (hg' z)
  smul_mem' := by
    intro r f hf p
    obtain ⟨C,hC,hc⟩ := hf p
    refine ⟨|r| * C,mul_nonneg (abs_nonneg _) hC,fun z => ?_⟩
    rw [map_smul,smul_eq_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc z) (abs_nonneg _)

variable {A : Type} {f : (Site → A) → ℝ}

theorem localized_iff : f ∈ localized A ↔ ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    (∀ x, |f x| ≤ C) ∧ ∀ m : ℕ, ∀ x y, (∀ i ∈ box m, x i = y i) →
      (1+(m:ℝ))^p * |f x - f y| ≤ C := by
  constructor
  · intro h p
    obtain ⟨C,hC,hc⟩ := h p
    refine ⟨C,hC,?_,fun m x y hs => hc (.variation m x y hs)⟩
    intro x
    simpa only [Probe.weight,one_pow,one_mul,Probe.point_apply] using hc (Probe.point x)
  intro h p
  obtain ⟨C,hC,hf,hc⟩ := h p
  refine ⟨C,hC,fun z => ?_⟩
  cases z with
  | point x => simpa only [Probe.weight,one_pow,one_mul,Probe.point_apply] using hf x
  | variation m x y hs => exact hc m x y hs

theorem localized_continuous [TopologicalSpace A] [DiscreteTopology A]
    (hf : f ∈ localized A) : Continuous f := by
  obtain ⟨C,_,_,hc⟩ := (localized_iff.mp hf) 1
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε)
  have hr : Continuous (fun y : Site → A => (box m).restrict y) := Finset.continuous_restrict _
  have hu : (∀ᶠ y in 𝓝 x, (box m).restrict y = (box m).restrict x) :=
    (hr.continuousAt (x := x)).eventually (p := fun z => z = (box m).restrict x)
      (by rw [nhds_discrete]; exact Filter.eventually_pure.mpr rfl)
  filter_upwards [hu] with y hy
  have hh := hc m y x fun i hi => congrFun hy ⟨i,hi⟩
  rw [pow_one] at hh
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (hh.trans_lt (by
    linarith only [he,(div_lt_iff₀ he).mp hm])) (by positivity)

end UniqueCFT.Report.Null
end

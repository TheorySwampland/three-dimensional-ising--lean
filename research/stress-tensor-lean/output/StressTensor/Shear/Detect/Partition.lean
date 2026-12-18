module

public import StressTensor.Joint.Probe.Basic
import Mathlib.Tactic.Linarith

/-!
Localize a large reading on a nonnegative smooth test.  A finite cover
suffices: remove a single smooth cutoff and iterate on the remainder.
No continuity of the linear functional in a test topology is needed.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped ContDiff

variable {ε r : ℝ} {f : RealTest} {x : Point 2}

def mass (f : RealTest) : ℝ := ∫ x, f x

theorem mass_zero (hf : ∀ x, 0 ≤ f x) (h : mass f = 0) : f = 0 := by
  apply SchwartzMap.ext
  intro x
  by_contra hx
  have hs : (Function.support (f : Point 2 → ℝ)).Nonempty := ⟨x,hx⟩
  have hp : 0 < mass f := (integral_pos_iff_support_of_nonneg hf f.integrable).mpr
    (f.continuous.isOpen_support.measure_pos volume hs)
  exact hp.ne' h

theorem mass_sub (f g : RealTest) : mass (f - g) = mass f - mass g :=
  integral_sub f.integrable g.integrable

variable (B : RealTest →ₗ[ℝ] ℝ)

theorem bound_in_ball (h : ∀ g, IsUnitBumpAt g x r → |B g| ≤ ε)
    (hf : ∀ y, 0 ≤ f y) (hs : Function.support ⇑f ⊆ Metric.closedBall x r) :
    |B f| ≤ ε * mass f := by
  have ha : 0 ≤ mass f := integral_nonneg hf
  rcases ha.eq_or_lt with he|hp
  · rw [← he,mass_zero hf he.symm,map_zero,abs_zero,mul_zero]
  have hb : IsUnitBumpAt ((mass f)⁻¹ • f) x r := by
    refine ⟨fun y => mul_nonneg (inv_nonneg.mpr ha) (hf y),?_,?_⟩
    · change (∫ y, (mass f)⁻¹ * f y) = 1
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hp.ne'
    · intro y hy
      apply hs
      intro hz
      exact hy (show (mass f)⁻¹ * f y = 0 by rw [hz,mul_zero])
  have ht := h _ hb
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at ht
  exact (div_le_iff₀ hp).mp ht

theorem bound_on_cover (hr : 0 < r) (s : Finset (Point 2))
    (h : ∀ x ∈ s, ∀ g, IsUnitBumpAt g x r → |B g| ≤ ε)
    (hf : ∀ y, 0 ≤ f y)
    (hs : ∀ y ∈ Function.support ⇑f, ∃ x ∈ s, y ∈ Metric.ball x (r/2)) :
    |B f| ≤ ε * mass f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = 0 := by
      apply SchwartzMap.ext
      intro y
      by_contra hy
      obtain ⟨x,hx,_⟩ := hs y hy
      exact Finset.notMem_empty x hx
    simp [he,mass]
  | @insert x s _ ih =>
    let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    let g : RealTest := (χ.hasCompactSupport.mul_right (f' := ⇑f)).toSchwartzMap
      (χ.contDiff.mul (f.smooth ⊤))
    have hg (y : Point 2) : g y = χ y * f y := rfl
    have hl : |B g| ≤ ε * mass g := by
      apply bound_in_ball B (h x (Finset.mem_insert_self _ _))
        (fun y => mul_nonneg (χ.nonneg' y) (hf y))
      intro y hy
      have ht : y ∈ Function.support (χ : Point 2 → ℝ) :=
        left_ne_zero_of_mul (show χ y * f y ≠ 0 from hy)
      rw [χ.support_eq] at ht
      exact Metric.ball_subset_closedBall ht
    have hq (y : Point 2) : (f - g) y = f y - χ y * f y := by rw [sub_apply,hg]
    have hr' : |B (f-g)| ≤ ε * mass (f-g) := by
      apply ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
      · intro y
        rw [hq]
        exact sub_nonneg.mpr (mul_le_of_le_one_left (hf y) χ.le_one)
      intro y hy
      have hn : f y - χ y * f y ≠ 0 := (hq y) ▸ (show (f-g) y ≠ 0 from hy)
      have hfy : f y ≠ 0 := by intro hz; exact hn (by rw [hz,mul_zero,sub_zero])
      obtain ⟨z,hz,hyz⟩ := hs y hfy
      rcases Finset.mem_insert.mp hz with rfl|hz
      · have hχ : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyz)
        exact False.elim (hn (by rw [hχ,one_mul,sub_self]))
      exact ⟨z,hz,hyz⟩
    rw [mass_sub] at hr'
    calc
      |B f| = |B (f-g) + B g| := by rw [map_sub,sub_add_cancel]
      _ ≤ |B (f-g)| + |B g| := abs_add_le _ _
      _ ≤ ε * mass f := by linarith only [hl,hr']

theorem localize (hr : 0 < r) (hc : HasCompactSupport ⇑f) (hf : ∀ y, 0 ≤ f y)
    (hn : ε * mass f < |B f|) :
    ∃ x ∈ tsupport ⇑f, ∃ g, IsUnitBumpAt g x r ∧ ε < |B g| := by
  classical
  by_contra! h
  obtain ⟨C,hC,hfin,hcover⟩ := hc.isCompact.finite_cover_balls (half_pos hr)
  apply hn.not_ge
  apply bound_on_cover B hr hfin.toFinset
    (fun x hx => h x (hC (hfin.mem_toFinset.mp hx))) hf
  intro y hy
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp (hcover (subset_tsupport _ hy))
  exact ⟨x,hfin.mem_toFinset.mpr hx,hyx⟩

end StressTensor.Shear.Detect

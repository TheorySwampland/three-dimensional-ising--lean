module

public import UniqueCFT.Lattice.Report.Null.Scalar
import Mathlib.Tactic.Abel

/-! Distinct residual multipliers have no nonzero intertwiner.
Consequently a coordinate kills the marks at all other levels,
including the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N N' H K : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    [AddCommGroup H] [Module A H] [AddCommGroup K] [Module A K] {B : Base A}

theorem intertwiner_zero {c d : A} {X : H →ₗ[A] H} {Y : K →ₗ[A] K}
    (hu : IsUnit (c-d)) (hx : B.Small 1 (X - c • LinearMap.id))
    (hy : B.Small 1 (Y - d • LinearMap.id)) (F : K →ₗ[A] H)
    (he : ∀ x, X (F x) = F (Y x)) : F = 0 := by
  have small (k : ℕ) : B.Small k F := by
    induction k with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ k ih =>
      intro x
      have hl := ih.push (hy x)
      rw [add_comm 1 k] at hl
      have hr := hx.push (ih x)
      have hf : (c-d) • F x ∈ B.layer H (k+1) := by
        have h := (B.layer H _).sub_mem hl hr
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
          he] at h
        rw [sub_smul]
        convert h using 1
        abel
      have ht := (B.layer H _).smul_mem (↑hu.unit⁻¹ : A) hf
      have hu' : (↑hu.unit⁻¹ : A) * (c-d) = 1 := hu.unit.inv_mul
      rw [smul_smul,hu',one_smul] at ht
      exact ht
  exact (small B.order).order_eq_zero

variable {D : Mode A E N H} {F : Mode A E N' K}
    {P : System B D} {Q : System B F}

theorem Readout.kill_range (r : Readout P) {x : E} (hx : x ∈ LinearMap.range P.σ) :
    r.L x = 0 := by
  obtain ⟨n,rfl⟩ := hx
  exact r.Lσ n

theorem Marker.disjoint (m : Marker P) (q : Marker Q) (hu : IsUnit (D.value-F.value))
    (hr : P.R = Q.R) (hs : LinearMap.range Q.σ ≤ LinearMap.range P.σ) :
    m.L.comp q.M = 0 := by
  refine intertwiner_zero hu m.Cbase q.Cbase _ fun y => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← m.LR,hr]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact m.toReadout.kill_range (hs (q.RM y)))

theorem Marker.vacuum (m : Marker P) (ℓ : E →ₗ[A] K) (hu : IsUnit (1-D.value))
    (hr : ∀ x, ℓ (P.R x) = ℓ x)
    (hs : ∀ n, ℓ (P.σ n) = 0) : ℓ.comp m.M = 0 := by
  have h₀ : B.Small 1 ((LinearMap.id : K →ₗ[A] K) - (1:A) • LinearMap.id) := by
    intro x
    rw [one_smul,sub_self,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  refine intertwiner_zero hu h₀ m.Cbase _ fun x => ?_
  obtain ⟨n,hn⟩ := m.RM x
  have he := congrArg ℓ hn
  rw [hs,map_sub,hr] at he
  exact sub_eq_zero.mp he.symm

theorem unit_gap {t u : ℝ} (h : t ≠ u) :
    IsUnit (algebraMap ℝ A t - algebraMap ℝ A u) := by
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _

end UniqueCFT.Report.Null
end

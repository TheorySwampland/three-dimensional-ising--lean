module

public import UniqueCFT.Analysis.Rigidity.Ward.CalibratedSum
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
public import UniqueCFT.Lattice.Report.Profile.Power

/-! Calibration after restriction of the input and output legs. The
transfer and the inserted leg act on the full level before restriction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity Rigidity.Profile Null
open scoped ContDiff

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n p : ℕ} {C : E ≃L[ℝ] E} {G : Grid (Fin 3) → E →L[ℝ] E →L[ℝ] E}

/-- Restriction of the two external legs of a pair operator. -/
def legMap (i : X →L[ℝ] E) (π : E →L[ℝ] X) :
    (E →L[ℝ] E) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => π.comp (T.comp i)
      map_add' := fun T U => by ext x; simp
      map_smul' := fun c T => by ext x; simp }

theorem legMap_apply (i : X →L[ℝ] E) (π : E →L[ℝ] X) (T : E →L[ℝ] E) (x : X) :
    legMap i π T x = π (T (i x)) := rfl

def legValue (i : X →L[ℝ] E) (π : E →L[ℝ] X) (v : E) :
    (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => legMap i π (T.flip v)
      map_add' := fun T U => by ext x; simp [legMap_apply]
      map_smul' := fun c T => by ext x; simp [legMap_apply] }

theorem legValue_apply (i : X →L[ℝ] E) (π : E →L[ℝ] X) (v : E)
    (T : E →L[ℝ] E →L[ℝ] E) (x : X) : legValue i π v T x = π (T (i x) v) := rfl

theorem calibrated_pair [CompleteSpace X]
    (h : Scheme (V := E →L[ℝ] E →L[ℝ] E) n (Rigidity.Profile.radial (Fin 3))
      (coupling C C C) G)
    (he : PowerEstimate n p 3 C) (f : Grid (Fin 3) → X →L[ℝ] X)
    (i : X →L[ℝ] E) (π : E →L[ℝ] X) (v : E)
    (A : X →L[ℝ] X) (P : ℕ → X →L[ℝ] X)
    (hP : ∀ j, P j = A + ∑' z, radialCut (((n:ℝ)^j)⁻¹ • realPoint z) • f z) :
    let K := Rigidity.Profile.kernel (V := E →L[ℝ] E →L[ℝ] E) n (coupling C C C) G
    let g := fun z => legValue i π v (K z)
    (∃ c > (0:ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ z, 1 < ‖realPoint z‖ →
      ‖f z - g (realPoint z)‖ ≤ M/‖realPoint z‖^(3+c)) →
    ∃ Γ : X →L[ℝ] X, ∃ c M N : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ N ∧ ∀ j : ℕ, 1 ≤ j →
      ‖P j - Ward.annulus radialCut g (j*Real.log n) - Γ‖ ≤
        M/(Real.exp (j*Real.log n))^c + N*(Real.exp (j*Real.log n))^(-1/2:ℝ) := by
  intro K g hf
  obtain ⟨c,hc,M,hM,hm⟩ := hf
  have hs (x : Rigidity.Profile.Vector) (hx : x ≠ 0) : ContDiffAt ℝ 1 g x := by
    have hu : x ∈ (Rigidity.Profile.radial (Fin 3)).region := norm_pos_iff.mpr hx
    have hk : ContDiffAt ℝ 1 K x :=
      (h.smooth.contDiffAt ((Rigidity.Profile.radial (Fin 3)).region_open.mem_nhds hu)).of_le
        (by simp)
    exact (legValue i π v).contDiff.contDiffAt.comp x hk
  have hg : ContinuousOn g {z | z ≠ 0} := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have hr (x : Rigidity.Profile.Vector) (hx : 1 ≤ ‖x‖) : ContDiffAt ℝ 1 g x :=
    hs x (norm_pos_iff.mp (zero_lt_one.trans_le hx))
  obtain ⟨R,hR,hB⟩ := three_power h he he he (legValue i π v)
  obtain ⟨Γ,R₁,R₂,h₁,h₂,hΓ⟩ := Ward.calibrated_sum (ρ := fun x => ‖x‖)
    (f := f) radialCut_cutoff hg continuous_norm norm_zero
    (fun _ => le_rfl) (fun _ ha x => norm_smul_of_nonneg ha.le x) hR hr
    (fun x hx => (hB x hx).1) (fun x hx => (hB x hx).2) hc
    hM hm A
  refine ⟨Γ,c,R₁,R₂,hc,h₁,h₂,fun j hj => ?_⟩
  have hlog : Real.exp (j*Real.log n) = (n:ℝ)^j := by
    rw [Real.exp_natCast_mul,Real.exp_log (base_pos h.base)]
  have h₂j : 2 ≤ Real.exp (j*Real.log n) := by
    rw [hlog]
    have hn : (2:ℝ) ≤ n := by exact_mod_cast h.base
    exact hn.trans (le_self_pow₀ (base_one h.base).le (Nat.ne_of_gt hj))
  have h₀j : 0 ≤ (j:ℝ)*Real.log n :=
    Real.one_le_exp_iff.mp (one_le_two.trans h₂j)
  have hb := hΓ _ h₀j h₂j
  rw [hP,hlog]
  rw [hlog] at hb
  exact hb

end UniqueCFT.Report.Profile
end

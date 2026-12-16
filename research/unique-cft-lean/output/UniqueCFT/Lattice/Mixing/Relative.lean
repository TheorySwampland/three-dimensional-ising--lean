module

public import UniqueCFT.Lattice.Mixing.Bounded
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.Wiring.Bound
import UniqueCFT.Lattice.Mirror.Cover.Predict
import UniqueCFT.Lattice.Mirror.Rescale
import Mathlib.Tactic.Ring

/-!
# Relative even mixing in the lattice Ising model

The free graph may be an arbitrary finite subdomain of the cubic lattice.
For two observables separated by a concentric annulus, project each onto
a shell within the annulus. The odds estimate bounds both projections
in uniform norm by twice their first moments. The replica comparison then
contributes the square of the wired correlation between the shells.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit

/-- Projecting to intermediate shells converts the uniform covariance
bound into a relative bound under the original finite Gibbs law. -/
theorem exists_even_projection (ν : CriticalState) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (D : Finset Site) (o : Site) (r s t R : ℕ),
      0 < r → k * r ≤ s → s ≤ t → k * t ≤ R →
      let J := coupling (graph D)
      ∀ F H : (↥D → Bool) → ℝ, SpinLocal (inside D o r) F →
        SpinLocal (outside D o R) H → (∀ σ, F (fun x => !σ x) = F σ) →
        |DSS.average J 0 (fun σ => F σ * H σ) - DSS.average J 0 F * DSS.average J 0 H| ≤
          32 * Wiring.wiredCorrelation J (surface D o s) (surface D o t) ^ 2 *
            DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨k, hk, h⟩ := exists_exterior_two ν
  refine ⟨k, hk, ?_⟩
  intro D o r s t R hr hs hst ht J F H hf hh he
  have hk' : 0 < k := by omega
  have hrs := (Nat.le_mul_of_pos_left r hk').trans hs
  have htR := (Nat.le_mul_of_pos_left t hk').trans ht
  have ht' := (hr.trans_le hrs).trans_le hst
  have hi := h D o r hr (inside D o r) (surface D o s)
    (fun _ hx => mem_inside.mp hx) (fun _ hx => hs.trans (mem_surface.mp hx).ge) 0
  have ho := h D o t ht' (surface D o t) (outside D o R)
    (fun _ hx => (mem_surface.mp hx).le) (fun _ hx => ht.trans (mem_outside.mp hx)) 0
  have hF := project_bound_of_crossRatio J _ _ F hi (by norm_num) hf
  have hH := project_bound_of_crossRatio J _ _ H (crossRatio_reverse ho) (by norm_num) hh
  have hu := covariance_even_bounded (graph D) hF hH (project_local _ _ _) (project_local _ _ _)
    (project_even J _ F he)
  dsimp only [J] at hu ⊢
  rw [average_project_pair D o s t hst F H (hf.mono (inside_mono D o r hrs))
    (hh.mono (outside_anti D o t htR)), average_project, average_project] at hu
  exact hu.trans_eq (by ring)

/-- Uniform finite-volume mixing with the even-channel density ratio.
No positivity, boundedness, or centering restriction on the test values
is needed because the spin space is finite. -/
theorem exists_even_relative (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (D : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      let J := coupling (graph D)
      ∀ F H : (↥D → Bool) → ℝ, SpinLocal (inside D o r) F →
        SpinLocal (outside D o R) H → (∀ σ, F (fun x => !σ x) = F σ) →
        |DSS.average J 0 (fun σ => F σ * H σ) - DSS.average J 0 F * DSS.average J 0 H| ≤
          C * (density ν R / density ν r) *
            DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨k, hk, hp⟩ := exists_even_projection ν
  obtain ⟨b, C, hb, hC, hw⟩ := Wiring.exists_wired_exterior ν
  have hk' : 0 < k := by omega
  have hb' : 2 ≤ b * k * k := hk.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hk'))
  refine ⟨b * k * k, 32 * C ^ 2 * ((2 * k : ℕ) : ℝ) ^ 8, hb', by positivity, ?_⟩
  intro D o r R hr hR J F H hf hh he
  obtain ⟨s, t, hs, hst, ht, hsk, htk⟩ := Mirror.separating_radii hk hb hr hR
  have hrs := (Nat.le_mul_of_pos_left _ hk').trans hs
  have hst' := (Nat.le_mul_of_pos_left _ hb).trans hst
  have htR := (Nat.le_mul_of_pos_left _ hk').trans ht
  have hs' := hr.trans_le hrs
  have ht' := hs'.trans_le hst'
  have hwire := hw D o s t hs' hst (surface D o s) (surface D o t)
    (fun _ hx => (mem_surface.mp hx).le) (fun _ hx => (mem_surface.mp hx).ge)
  have hw₀ := Wiring.wiredCorrelation_nonneg (coupling_nonneg (graph D))
    (surface D o s) (surface D o t)
  have hsq := pow_le_pow_left₀ hw₀ hwire 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (density_pos ν ht').le (density_pos ν hs').le)] at hsq
  have hscale : density ν t / density ν s ≤
      ((2 * k : ℕ) : ℝ) ^ 8 * (density ν R / density ν r) :=
    Mirror.ratio_rescale ν true hr hrs hsk ht' htR htk
  refine (hp D o r s t R hr hs hst' ht F H hf hh he).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (average_abs_nonneg J 0 F))
    (average_abs_nonneg J 0 H)
  refine (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hscale (sq_nonneg C)))
    (by norm_num : (0 : ℝ) ≤ 32)).trans_eq ?_
  ring

end UniqueCFT.Mixing

end

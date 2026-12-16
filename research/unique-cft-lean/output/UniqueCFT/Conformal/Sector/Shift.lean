module

public import UniqueCFT.Conformal.Sector.Uniform
public import UniqueCFT.Conformal.Sector.Rotation
public import UniqueCFT.Conformal.Modular.Sector.Shift
import Mathlib.Analysis.SpecificLimits.Basic

/-! Equicontinuity of the scalar reading under angular translations
on a bounded range of inverse radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

theorem reading_uniform (K : Kinematics G) {c d : ℝ}
    (h₀ : Admits G ξ (const c)) (h₁ : Admits G ξ (const d)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ F : Profile,
      const c ≤ F → F ≤ const d →
      |reading G ξ (fun y => F (y-t)) - reading G ξ F| < ε := by
  by_contra! hh
  choose t ht using fun n : ℕ => hh (1/((n:ℝ)+1)) (by positivity)
  choose F hF hF' hξ using fun n => (ht n).2
  let S (n : ℕ) (y : ℝ) := F n (y-t n)
  have hT : Tendsto t atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (ht n).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n : ℕ) := G.net.alg (cone (F n))
  let B (n : ℕ) := G.net.alg (cone (S n))
  have ha (n : ℕ) : G.net.alg (cone (const d)) ≤ A n := G.net.mono (cone_anti (hF' n))
  have hb (n : ℕ) : A n ≤ G.net.alg (cone (const c)) := G.net.mono (cone_anti (hF n))
  have hc (n : ℕ) : G.net.alg (cone (const d)) ≤ B n :=
    G.net.mono (cone_anti (show S n ≤ const d from fun y => hF' n (y-t n)))
  have hd (n : ℕ) : B n ≤ G.net.alg (cone (const c)) :=
    G.net.mono (cone_anti (show const c ≤ S n from fun y => hF n (y-t n)))
  have hs := Regular.orbit_limit h₁ h₀ ha hb hc hd (fun n => K.vacuum_weyl 0 (t n))
    (fun n => UniqueCFT.Modular.Sector.cone_shift K (t n) (F n))
    ((rotation_limit K ξ).comp hT)
  obtain ⟨n,hn⟩ := (hs.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa))).exists
  apply (hξ n).not_gt
  rw [abs_sub_comm]
  exact hn

end UniqueCFT.Entropy.Sector
end

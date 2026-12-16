module

public import UniqueCFT.Conformal.Sector.Limit
public import UniqueCFT.Geometry.Sector.Exhaustion
import Mathlib.Tactic.Linarith

/-! An exhaustion that flattens the central part of a quadratic
angular profile first tends to the capped region. Its algebra is
identified with the unbounded cone by the ray-removal theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

theorem reading_limit {c t z : ℝ} {F : ℕ → Profile} (_hc : 0 < c) (ht : 0 < t)
    (hq : Admits G ξ (parabola t z c)) (ha : Admits G ξ (const c))
    (he : G.net.alg (sector (const c) t⁻¹) = G.net.alg (cone (const c)))
    (hl : ∀ n, const c ≤ F n) (hu : ∀ n, F n ≤ parabola t z c)
    (hf : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ R → F n y = c) :
    Tendsto (fun n => reading G ξ (F n)) atTop (𝓝 (reading G ξ (const c))) := by
  have hs : Fits c t z (const c) :=
    ⟨continuous_const,fun _ => le_rfl,fun y => (Fits.roof ht c z).lower y⟩
  let V := fun n => G.net.alg (cone (F n))
  have hi : LocalLower G.net (sector (const c) t⁻¹) V atTop := by
    intro p hp
    obtain ⟨m,hm⟩ := hs.exists_trim ht hp
    obtain ⟨δ,R,_,hr⟩ := trim_compact c t z m (const c)
    refine ⟨_,isOpen_cone _,hm.1,?_⟩
    filter_upwards [hf (R+|z|)] with n hn
    apply G.net.mono
    apply cone_anti
    intro y
    by_cases hy : R ≤ |y-z|
    · rw [hr y (.inr hy)]
      exact hu n y
    · rw [hn y (by linarith only [hy, abs_sub_abs_le_abs_sub y z])]
      exact (hs.trimmed m).lower y
  have hh := hi.core (isOpen_sector _ _)
  rw [he] at hh
  exact Regular.tendsto_up ha hq hh
    (Eventually.of_forall fun i => G.net.mono (cone_anti (hu i)))
    (Eventually.of_forall fun i => G.net.mono (cone_anti (hl i)))

end UniqueCFT.Entropy.Sector
end

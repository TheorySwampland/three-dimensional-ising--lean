module

public import UniqueCFT.Conformal.Pressure.Aligned
import Mathlib.Tactic.Linarith

/-! A lower approximation needs only the pressure at the original
profile. Its own index is the common smaller pivot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ι : Type*} [Preorder ι] {r : RailFamily G.vacuum ι}
    {i j : ι} {f g p w : Profile} {C γ u t o : ℝ}

def AlignedPair.of_below (a : Placement r) (side : Bool) (m : FeeFrame G.vacuum)
    (h₁ : j ≤ i) (e₁ : r.moving (!side) j = r.moving (!side) i)
    (d : PatchDensity G (m.map (join (r.fixed side i) (join a.left a.right)))
      f (Icc (u-γ-o) (t+γ-o)) C)
    (hi : m.map (r.moving side i) = oppositeCut G.net f)
    (hj : m.map (r.moving side j) = oppositeCut G.net g)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg' : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (hs : ∀ x, f x - g x = p (x+o) - w (x+o)) (hle : w ≤ p) :
    AlignedPair G a i j u t γ C p w := by
  have hfg : g ≤ f := fun x => sub_nonneg.mp ((hs x).symm ▸ sub_nonneg.mpr (hle (x+o)))
  have he : r.fixed side j = r.fixed side i := congrArg (fun X => join X r.cap) e₁
  refine ⟨side,j,h₁,le_rfl,e₁,rfl,m,o,f,g,f,hi,hj,?_,hf,hg,?_,?_,hs,?_⟩
  · rw [show (fun x => min (f x) (g x)) = g from funext fun x => min_eq_right (hfg x)]
    exact hj
  · rw [sub_self]
    exact Direction.zero
  · obtain ⟨M,hM⟩ := hf'
    obtain ⟨N,hN⟩ := hg'
    refine ⟨sub_nonneg.mpr hfg,hf.sub hg,M+N,fun x => ?_⟩
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hM x) (hN x)))
  · rwa [he]

end UniqueCFT.Entropy.Pressure
end

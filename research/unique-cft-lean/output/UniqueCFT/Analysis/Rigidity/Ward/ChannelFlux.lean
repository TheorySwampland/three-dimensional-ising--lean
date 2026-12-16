module

public import UniqueCFT.Analysis.Rigidity.Ward.Coefficient
public import UniqueCFT.Analysis.Rigidity.Ward.ShellIdentity

/-! Obtain the one-leg shell flux from lower-order two- and
three-point Ward equations and a discrete short-distance expansion.
The argument needs neither a classification of all three-point
functions nor prior vanishing of any lower-energy channels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (separation)
open MeasureTheory Real

variable {α E F V : Type*} [Fintype α] {W : α → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : E →L[ℝ] E} {K : Kernel (Fin 2) E V} {p : Position}
    {χ : Position → ℝ} {R : ℝ} {g : Position → E →L[ℝ] F}
    {P : F →L[ℝ] E} {I : E →L[ℝ] F} {H : Position → E → F →L[ℝ] V}
    {K' : Kernel (Option (Fin 2)) E V} {G : ∀ i, Position → W i} {a : α}
    {T : ∀ i, Position → E → E → W i →L[ℝ] V} {w : E}

theorem Channels.flux (h : Channels a G)
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hk : WardLaw D K) (hs : ∀ y ∈ (separation (Fin 2)).region, Joint K y)
    (hk' : WardLaw D K') (hs' : ∀ y ∈ (separation (Option (Fin 2))).region, Joint K' y)
    (hw : D w = 0) (hc : TripleExpansion K' w G T)
    (hp : p ≠ 0)
    (hn : ∀ x y, (∀ u, K (pairAt p) ![x,u] = K (pairAt p) ![y,u]) → x = y)
    (hi : ∀ q, q ≠ 0 → ∀ v u, H q u (I v) = K (pairAt q) ![v,u])
    (hf : ∀ v t, I (P (annulus χ (fun z => g z v) t)) = annulus χ (fun z => g z v) t)
    (he : ∀ q, q ≠ 0 → ∀ z, z ≠ 0 → ∀ v u, H q u (g z v) = T a q v u (G a z)) :
    Flux D (annulus χ (projected P g))
      (∫ z, fderiv ℝ χ z (-z) • projected P g z) := by
  apply annulus_flux hχ (projected_continuous P hg)
  refine shell_identity hχ hg hk hs hp hn hi hf ?_
  intro z hz s v u
  rw [he _ (smul_ne_zero (exp_pos _).ne' hp) _ (smul_ne_zero (exp_pos _).ne' hz),
    he p hp z hz]
  exact h.paired hk' hs' hw hc hp hz s v u

end UniqueCFT.Rigidity.Ward
end

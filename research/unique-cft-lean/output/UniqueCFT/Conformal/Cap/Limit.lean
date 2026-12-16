module

public import UniqueCFT.Geometry.Sector.TiltLimit
public import UniqueCFT.Conformal.Sector.Limit
import Mathlib.Tactic.Positivity

/-! Strong exhaustion of a cone gives convergence of the scalar
modular readings. A fixed lower region controls both logarithmic
tails, so all intermediate cuts have the required domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Geometry.Sector Filter Set
open Geometry.Cone (tilted vertical)
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : H} {F U : Profile} {t ε θ : ℝ}

theorem Admits.reading_limit {l : Filter ι} [l.IsCountablyGenerated]
    (h : Admits G ξ F) (hu : Admits G ξ U) {A : ι → Profile}
    (hl : ∀ᶠ i in l, F ≤ A i) (hb : ∀ᶠ i in l, A i ≤ U)
    (he : ∀ p ∈ cone F, ∃ D : Profile, p ∈ cone D ∧ ∀ᶠ i in l, A i ≤ D) :
    Tendsto (fun i => reading G ξ (A i)) l (𝓝 (reading G ξ F)) := by
  have hc : LocalLower G.net (cone F) (fun i => G.net.alg (cone (A i))) l := by
    intro p hp
    obtain ⟨D,hd,hD⟩ := he p hp
    exact ⟨_,isOpen_cone D,hd,hD.mono fun _ hi => G.net.mono (cone_anti hi)⟩
  exact Regular.tendsto_up h hu (hc.core (isOpen_cone F))
    (hb.mono fun _ hi => G.net.mono (cone_anti hi))
    (hl.mono fun _ hi => G.net.mono (cone_anti hi))

theorem reading_tilted_limit (ht : 0 < t) (hv : Admits G ξ (vertical t))
    (hc : Admits G ξ (tilted 0 t θ)) :
    Tendsto (fun ε => reading G ξ (tilted ε t θ)) (𝓝[>] 0)
      (𝓝 (reading G ξ (tilted 0 t θ))) := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have h₂ (s : ℝ) (hs : 0 < s) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < s :=
    (gt_mem_nhds hs : ∀ᶠ ε : ℝ in 𝓝 0, ε < s).filter_mono nhdsWithin_le_nhds
  apply hc.reading_limit hv (h₁.mono fun _ he => tilted_mono ht θ he.le)
    ((h₂ 1 one_pos).mono fun _ he => tilted_le_vertical ht he.le θ)
  intro p hp
  obtain ⟨e,he,hp'⟩ := tilted_exhaust ht hp
  exact ⟨_,hp',(h₂ e he).mono fun _ h => tilted_mono ht θ h.le⟩

/-- Restrict the dilation of an inverse radius to a prescribed upper
profile so as to keep the common lower region in the exhaustion. -/
def clipped (F U : Profile) (d : ℝ) : Profile := ((1+d) • F) ⊓ U

theorem le_clipped (hf : 0 ≤ F) (hu : F ≤ U) {d : ℝ} (hd : 0 < d) :
    F ≤ clipped F U d :=
  le_inf (fun y => le_mul_of_one_le_left (hf y) (le_add_of_nonneg_right hd.le)) hu

theorem Admits.clipped_limit (h : Admits G ξ F) (hu : Admits G ξ U)
    (hf : 0 ≤ F) (hb : F ≤ U) :
    Tendsto (fun d => reading G ξ (clipped F U d)) (𝓝[>] 0) (𝓝 (reading G ξ F)) := by
  apply h.reading_limit hu
    ((eventually_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d).mono
      fun _ hd => le_clipped hf hb hd) (.of_forall fun _ => inf_le_right)
  intro p hp
  obtain ⟨e,he,he'⟩ := cone_scale_exhaust hp
  refine ⟨_,he',?_⟩
  filter_upwards [(gt_mem_nhds he : ∀ᶠ d : ℝ in 𝓝 0, d < e).filter_mono
    nhdsWithin_le_nhds] with d hd
  exact le_trans inf_le_left fun y =>
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hd.le) (hf y)

end UniqueCFT.Entropy.Sector
end

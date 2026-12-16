module

public import UniqueCFT.Conformal.Sector.Reading
public import UniqueCFT.Geometry.Sector.ThinSlice
public import UniqueCFT.Entropy.Pulse.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removal of a finite height restriction for bounded angular profiles.
The causal propagation uses a single strict global slice locally at each
point. A small depth cap fills the near-apex part of that slice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

open Geometry.Pulse Geometry.RayCut

variable {a b c : ℝ} {T : Translation H}

/-- The physical ray-removal assertion written in the coordinates of
the sector. -/
def Rays (G : Ground H) : Prop :=
  ∀ c b : ℝ, 0 < c → 0 < b →
    G.net.alg (sector (const c) b) = G.net.alg (cone (const c))

theorem rays_of_tube (ht : T.Covariant G.net.alg)
    (h : ∀ a b : ℝ, 0 < a → 0 < b →
      G.net.alg (tube a a b) = G.net.cut (quad a⁻¹)) : Rays G := by
  intro c b hc hb
  rw [sector_const hc,cone_const hc,← shifted_tube]
  have he := h _ _ (inv_pos.mpr hc) hb
  rw [Net.cut,inv_inv] at he
  apply VonNeumannAlgebra.ext
  intro x
  rw [ht,ht,he]

private theorem slice_exists {p : Point} (h : p ∈ cone F) (ha : 0 < a) (hb : 0 < b) :
    ∃ R δ : ℝ, δ ∈ Ioc (0 : ℝ) 1 ∧ p ∈ innerCone F R δ ∧ (2*R)^2*δ < a*b := by
  let R := time p + 1
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := (ht.const_mul (2*R)).const_add ‖position p‖
  have hw := ht.const_mul ((2*R)^2)
  rw [mul_zero,add_zero] at hv
  rw [mul_zero] at hw
  obtain ⟨δ,hd,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually (gt_mem_nhds one_pos)).and
      ((hv.eventually (gt_mem_nhds (cone_future h))).and
        (hw.eventually (gt_mem_nhds (mul_pos ha hb)))))).exists
  exact ⟨R,δ,⟨hd,le_of_lt h₁⟩,⟨h,lt_add_one _,h₂⟩,h₃⟩

theorem sector_eq_cone (hp : Entropy.Pulse.Propagates G.net) (hr : Rays G)
    (hb : 0 < b) (hf : ∃ d : ℝ, F ≤ const d) :
    G.net.alg (sector F b) = G.net.alg (cone F) := by
  obtain ⟨d,hd⟩ := hf
  let c := max d 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hl : G.net.alg (cone (const c)) ≤ G.net.alg (sector F b) := by
    rw [← hr c b hc hb]
    exact G.net.mono (sector_anti (hd.trans (fun _ => le_max_left _ _)) _)
  let U := cone (const c) ∪ sector F b
  have ho : IsOpen U := (isOpen_cone _).union (isOpen_sector _ _)
  have hu : G.net.alg U ≤ G.net.alg (sector F b) := by
    apply G.net.generate _ _ ho
    intro p h
    rcases h with h|h
    · exact ⟨_,isOpen_cone _,h,hl⟩
    · exact ⟨_,isOpen_sector _ _,h,le_rfl⟩
  refine le_antisymm (G.net.mono inter_subset_left) ?_
  apply G.net.generate _ _ (isOpen_cone _)
  intro p h
  obtain ⟨R,δ,hδ,hp',hh⟩ := slice_exists h (inv_pos.mpr hc) hb
  refine ⟨_,open_innerCone _ _ _,hp',(hp (thinSlice R hδ) _ U (open_innerCone _ _ _) ho ?_).trans hu⟩
  intro x hx y hy hs
  simpa only [inv_inv] using thin_shadow (inv_pos.mpr hc) hb hδ hh hx hy hs

end UniqueCFT.Entropy.Sector
end

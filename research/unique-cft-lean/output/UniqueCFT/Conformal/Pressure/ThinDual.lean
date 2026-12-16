module

public import UniqueCFT.Conformal.Pressure.ThinFrame
public import UniqueCFT.Conformal.Notch.Result
import Mathlib.Tactic.Linarith

/-!
# Exact duality after a bounded opening

A positive thickness is allowed in bounded-region duality. Translation
continuity then closes that thickness on the unbounded side, with the
same opening throughout. No regularity of the dilation parameter is
needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter
open Pulse UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {f : Profile} {O : Set ℂ}
    {T : Translation H} {A : VonNeumannAlgebra H}

theorem upper_remove_level (ht : T.Covariant N.alg) (hf : Roof f)
    (h : ∀ e : ℝ, 0 < e → A ≤ planeNet N (upper f e)) : A ≤ planeNet N (upper f 0) := by
  have h₀ : Tendsto (fun e : ℝ => (e,(0 : ℝ),e)) (𝓝[>] 0) (𝓝 (0 : Point)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt
  rw [planeNet_open _ (upper_open hf _)]
  intro B hb
  apply mem_of_strong _ (T.tendsto_act h₀ B)
  filter_upwards [self_mem_nhdsWithin] with e he
  apply (ht _ _ _).mp
  have hm : (fun z => z + (⟨0,e⟩ : ℂ)) ⁻¹' upper f 0 = upper f e := by
    ext z
    simp [upper,sub_lt_iff_lt_add]
  have h' := h e he
  rw [planeNet_open _ (upper_open hf _)] at h'
  change B ∈ N.alg (shifted (plane ⟨0,e⟩) (develop (upper f 0)))
  rw [shifted_develop,hm]
  exact h' hb

theorem Choice.dual [TopologicalSpace.SeparableSpace H] (ht : T.Covariant G.net.alg)
    (hΩ : ‖G.vacuum‖ = 1) (hl : Sweep.PlanarLocal (planeNet G.net))
    (hs : Removable (planeNet G.net)) (ho : Outer (planeNet G.net))
    (hf : Roof f) (c : Choice G.vacuum (planeNet G.net) f O) :
    cap (G.net.cut 0).commutant (planeNet G.net (opening f)) = planeNet G.net (upper f 0) := by
  rw [← planeNet_above_zero]
  have hb : Apart (planeNet G.net (upper f 0)) (planeNet G.net (above 0)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact hl.isotone (upper_half hf)
  refine le_antisymm ?_ (hb.join_right (hl.locality (disjoint_opening f)))
  by_cases hn : (opening f).Nonempty
  · exact upper_remove_level ht hf (fun _ he => c.recover hf hl hs ho hΩ (plane_cyclic G)
      hn (opening_test G hl hf hn) he)
  have hz (x : ℝ) : f x = 0 :=
    le_antisymm (le_of_not_gt fun h => hn
      ⟨⟨x,f x/2⟩,half_pos h,half_lt_self h⟩) (hf.nonneg _)
  apply (anti (le_join_left _ _)).trans
  rw [VonNeumannAlgebra.commutant_commutant]
  exact hl.isotone fun z h => by simpa only [upper,mem_ofPred_eq,hz,sub_zero] using
    (show 0 < z.im from h)

end UniqueCFT.Entropy.Notch
end

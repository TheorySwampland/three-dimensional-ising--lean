module

public import UniqueCFT.Selection.Loop.RollReceive
import Mathlib.Analysis.Real.Pi.Bounds

/-! A uniform-in-cutoff estimate gives the exact modulus required in
the loop comparison. The mesh threshold still depends on the chosen
positive lower cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Real Filter Set Entropy Entropy.Sweep
open scoped Topology

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M : ℝ} {H : LoopData P S M} {t : ℕ → ℝ}

theorem collar_modulus
    (h : ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) (b/4), ∀ᶠ j in atTop,
      Q.fixed H (t j) (2*b) - Q.fixed H (t j) (2*δ) ≤ ε) :
    Q.CollarBound H t := by
  let W (b : ℝ) := {e : ℝ | 0 ≤ e ∧ ∀ δ ∈ Ioc (0:ℝ) b, ∀ᶠ j in atTop,
      Q.fixed H (t j) b - Q.fixed H (t j) δ ≤ e}
  have hw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ b in 𝓝[>] (0:ℝ), ε ∈ W b := by
    have ht : Tendsto (fun b : ℝ => b/2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hm : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
        simpa only [id_eq,zero_div] using hm.div_const 2
      filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
      exact half_pos hb
    filter_upwards [ht.eventually (h ε hε), Ioc_mem_nhdsGT pi_pos] with b hh hb
    refine ⟨hε.le,?_⟩
    intro δ hδ
    let d := min (δ/2) (b/16)
    have hd : d ∈ Ioo (0:ℝ) (b/2/4) :=
      ⟨lt_min (half_pos hδ.1) (div_pos hb.1 (by norm_num)),
        (min_le_right _ _).trans_lt (by linarith only [hb.1])⟩
    have he : 2*d ≤ δ := by linarith only [show d ≤ δ/2 from min_le_left _ _]
    filter_upwards [hh _ hd] with j hj
    rw [mul_div_cancel₀ b two_ne_zero] at hj
    exact le_trans (sub_le_sub_left ((Q.column H (t j)).mono
      ⟨mul_pos two_pos hd.1,he.trans (hδ.2.trans hb.2)⟩ ⟨hδ.1,hδ.2.trans hb.2⟩ he) _) hj
  have hl (b : ℝ) : BddBelow (W b) := ⟨0,fun _ h => h.1⟩
  refine ⟨fun b => sInf (W b),tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro z hz
    filter_upwards [hw 1 one_pos] with b hb
    exact hz.trans_le (le_csInf ⟨1,hb⟩ (fun _ hs => hs.1))
  · intro z hz
    filter_upwards [hw _ (half_pos hz)] with b hb
    exact (csInf_le (hl b) hb).trans_lt (half_lt_self hz)
  filter_upwards [hw 1 one_pos] with b hb δ hδ c hc
  obtain ⟨e,he,he'⟩ := exists_lt_of_csInf_lt (show (W b).Nonempty from ⟨_,hb⟩) hc
  exact (he.2 δ hδ).mono fun _ hj => hj.trans_lt he'

end UniqueCFT.Selection.AngularProbe
end

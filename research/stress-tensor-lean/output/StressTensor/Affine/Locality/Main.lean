module

public import StressTensor.Affine.Locality.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Arbitrary-order localization for a Lipschitz velocity and a bounded
scalar modulation. All differences use the same spin sample and the
same Gaussian channels, before averaging or centering. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTModel.Ising3D UniqueCFT.Observation

variable {D : Finset Site} {ν : CriticalState} {s : ℕ} {α d B H K C N l : ℝ}

theorem contrast_split (ν : CriticalState) (b : Site → ℝ) (T U : Finset ↥D)
    (u : Velocity) (γ : Site → ℝ) :
    contrast ν b T U u γ = contrast ν b T U u 0 + contrast ν b T U 0 γ := by
  have he (S : Finset ↥D) : spinScore ν b u γ S = spinScore ν b u 0 S + spinScore ν b 0 γ S := by
    funext z
    simpa only [add_zero, zero_add] using! score_add ν D b u 0 0 γ (report D b S z.1 z.2)
  unfold contrast
  rw [he T, he U]
  abel

theorem cropError_split (ν : CriticalState) (E : Finset Site) (b : Site → ℝ) (T U : Finset ↥D)
    (u : Velocity) (γ : Site → ℝ) :
    cropError ν E b T U u γ = cropError ν E b T U u 0 + cropError ν E b T U 0 γ := by
  unfold cropError
  rw [contrast_split ν b T U u γ, contrast_split ν (padded E b) T U u γ]
  abel

structure GainScale (ν : CriticalState) (s : ℕ) (α d B N l H K C : ℝ) : Prop where
  hs : 0 < s
  hl : l ≤ 1
  hK : 0 < K
  hC : 0 < C
  hN : 0 ≤ N
  part : PartitionAt s l H K
  patch : GainPatch ν s α d l (B*(H*1)) (N+7) C

theorem gain_scale (ν : CriticalState) (hα : 0 < α) (hd : 0 < d) (hB : 0 < B) (hN : 0 ≤ N) :
    ∃ l H K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, GainScale ν s α d B N l H K C := by
  obtain ⟨l, hl, hl', h⟩ := gain_patch ν hα hd (show 0 ≤ N+7 by positivity)
  obtain ⟨H,K,hH,hK,hpart⟩ := partition_at hl hl'
  obtain ⟨C,hC,hp⟩ := h (B*(H*1)) (by positivity)
  refine ⟨l,H,K,C,hK,hC,?_⟩
  filter_upwards [hpart,hp,eventually_gt_atTop (0:ℕ)] with s ha hb hs
  exact ⟨hs, hl', hK, hC, hN, ha, hb⟩

variable {l' H' K' C' : ℝ}

theorem combined_crop (h : Scale ν s α d B N l H K C) (g : GainScale ν s α d B N l' H' K' C') :
    RawCrop ν s α d B N (total K (factor C (N+7)) + total K' (factor C' (N+7))) := by
  intro D E _ y L W hW hn hD he b T U hup hpos hlo ht u γ hv
  have hv₁ := (velocityModel D u h).crop h.hs h.hl h.hK h.hC h.hB.le h.hN h.part
    (show Moderate y s B u from ⟨hv.value, hv.lip⟩) hup hpos hlo ht hW hn hD he
  have hv₂ := (gainModel D g.hs g.hl hv.gain g.patch).crop g.hs g.hl g.hK g.hC
    zero_le_one g.hN g.part (seed_moderate s y) hup hpos hlo ht hW hn hD he
  change L2Bound _ (cropError ν E b T U u γ) _
  rw [cropError_split, add_mul]
  exact hv₁.add hv₂

theorem combined_far (h : Scale ν s α d B N l H K C) (g : GainScale ν s α d B N l' H' K' C') :
    RawFar ν s α d B N (total K (factor C (N+7)) + total K' (factor C' (N+7))) := by
  intro D y L hL hD hy hy' b T U hup hpos hlo ht u γ hv hz
  have hv₁ := (velocityModel D u h).far h.hs h.hl h.hK h.hC h.hB.le h.hN h.part
    (show Moderate y s B u from ⟨hv.value, hv.lip⟩) hup hpos hlo ht hL hD hy hy'
    (fun i hi => ⟨(hz i hi).1, rfl⟩)
  have hv₂ := (gainModel D g.hs g.hl hv.gain g.patch).far g.hs g.hl g.hK g.hC
    zero_le_one g.hN g.part (seed_moderate s y) hup hpos hlo ht hL hD hy hy'
    (fun i hi => ⟨rfl, (hz i hi).2⟩)
  change L2Bound _ (contrast ν b T U u γ) _
  rw [contrast_split, add_mul]
  exact hv₁.add hv₂

theorem raw_local (ν : CriticalState) {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    RawLocal ν α d := by
  intro B N hB hN
  obtain ⟨l,H,K,C,hK,hC,h⟩ := scale ν hα hd hB hN
  obtain ⟨l',H',K',C',hK',hC',g⟩ := gain_scale ν hα hd hB hN
  refine ⟨_, add_pos (sum_pos hK hC N) (sum_pos hK' hC' N), ?_⟩
  filter_upwards [h,g] with s hs gs
  exact ⟨combined_crop hs gs, combined_far hs gs⟩

end StressTensor.Affine.Locality
end

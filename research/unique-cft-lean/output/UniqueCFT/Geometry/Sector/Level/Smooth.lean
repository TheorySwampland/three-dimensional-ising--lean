module

public import UniqueCFT.Geometry.Sector.Level.Majorant
public import UniqueCFT.Geometry.Sector.Level.Cost
import Mathlib.Tactic.Linarith

/-! Lipschitz descent preserves half the separation of the two
changes. Only the tail of the majorant sequence is used in the
separation law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

theorem split_of_continuous
    (hd : ∀ {c d : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}, 0 < c →
      (∀ n, Band c d (F n)) → Band c d G → Antitone F →
      (∀ y, Tendsto (fun n => F n y) atTop (𝓝 (G y))) →
      Tendsto (fun n => H (F n)) atTop (𝓝 (H G)))
    (hs : ∀ {c d z η : ℝ} {F G : ℝ → ℝ}, 0 < c → 0 < η → Band c d F → Band c d G →
      Continuous F → Continuous G →
      (∀ y, z-η ≤ y → F y = c) → (∀ y, y ≤ z+η → G y = c) →
      H F + H G = H (F ⊔ G) + H (fun _ => c))
    {η : ℝ} (hc : 0 < c) (he : 0 < η) (hf : Band c d F) (hg : Band c d G)
    (hl : ∀ y, z-η ≤ y → F y = c) (hr : ∀ y, y ≤ z+η → G y = c) :
    H F + H G = H (F ⊔ G) + H (fun _ => c) := by
  have ht := hd hc hf.majorant_band hf hf.majorant_mono hf.majorant_limit
  have hu := hd hc hg.majorant_band hg hg.majorant_mono hg.majorant_limit
  have hv := hd (F := fun n => majorant F n ⊔ majorant G n) hc
    (fun n => (hf.majorant_band n).sup (hg.majorant_band n)) (hf.sup hg)
    (fun _ _ hn => sup_le_sup (hf.majorant_mono hn) (hg.majorant_mono hn))
    (fun y => (hf.majorant_limit y).max (hg.majorant_limit y))
  refine tendsto_nhds_unique ((ht.add hu).congr' ?_) (hv.add_const (H (fun _ => c)))
  have hδ := half_pos he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((d-c)/(η/2)))] with n hn
  have h := (div_le_iff₀ hδ).mp hn
  apply hs (z := z) hc hδ (hf.majorant_band n) (hg.majorant_band n)
    (hf.majorant_continuous n) (hg.majorant_continuous n)
  · intro x hx
    apply hf.majorant_const hδ h
    intro y hy
    rw [Real.dist_eq] at hy
    exact hl y (by linarith only [hx,(abs_lt.mp hy).2])
  intro x hx
  apply hg.majorant_const hδ h
  intro y hy
  rw [Real.dist_eq] at hy
  exact hr y (by linarith only [hx,(abs_lt.mp hy).1])

end UniqueCFT.Geometry.Sector.Level
end

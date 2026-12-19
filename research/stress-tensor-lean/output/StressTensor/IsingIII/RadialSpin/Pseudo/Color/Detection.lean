module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Color.Selection
import StressTensor.Color.Main
import StressTensor.Color.Extension
import StressTensor.ParityBridge.Cluster
import StressTensor.Detect.Main
import Mathlib.Tactic.Ring

/-! Detect two nonzero states with a single paired annular word.
When the detector parities differ, the positive four-color vacuum word
supplies exactly the missing color in each channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Filter MeasureTheory UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.ParityBridge
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ} {n : ℕ}

private theorem state_product (hx : Third hμ hcf x) (c : Fin n → Fin 4) (f : Fin n → RealTest) :
    MemLp (fun ω => x.val ω * word c f ω) 2 μ.toMeasure :=
  (third_product hx (word_memLp hμ c f)).ae_eq (.of_forall fun _ => mul_comm _ _)

/-- For a prescribed exterior color parity, choose an interior detector
whose concatenation with the exterior word is paired. -/
private theorem matching_detector (hy : Third hμ hcf y) (ny : y ≠ 0) {c : Fin n → Fin 4}
    (hc : parity c = first ∨ parity c = second) :
    ∃ (m : ℕ) (d : Fin m → Fin 4) (g : Fin m → RealTest), Paired (Fin.append d c) ∧
      (∀ i, Probe (g i)) ∧ (∀ i, tsupport ⇑(g i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) ∧
      (∫ ω, y.val ω * word d g ω ∂μ.toMeasure) ≠ 0 := by
  obtain ⟨m, d, g, hg, hi, hd, hn⟩ := detect_inside hμ ny
  rcases align (parity_of_wide hy.1 hn) hc with hp | hp
  · exact ⟨m, d, g, hp, hg, hi, hd, hn⟩
  obtain ⟨u, hu, he, hw⟩ := Color.exists_positive hμ
  have hl := cluster hμ hcf (word_memLp hμ id u) (state_product hy d g)
    (word_inside μ id hu) (state_word_outside y d hg)
  obtain ⟨t, ht⟩ := (Color.extend_of_limit hg hi hd hn hu he hw.ne' hl).exists
  exact ⟨m + 4, Fin.append d id, Fin.append g (fun i => dilate Δ t (u i)), hp, ht⟩

theorem nonzero_annulus (hx : Third hμ hcf x) (hy : Third hμ hcf y)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ (k : ℕ) (e : Fin k → Fin 4) (F : Fin k → RealTest),
      Paired e ∧ (∀ i, Probe (F i)) ∧
      (∀ i, tsupport ⇑(F i) ⊆ outside (Real.exp (-t)) ∩ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      sandwich hcf.1 t x y (word e F) ≠ 0 := by
  obtain ⟨n, c, f, hf, hfo, hfd, hxf⟩ := detect_outside hμ nx
  obtain ⟨m, d, g, hp, hg, hgi, hgd, hyg⟩ := matching_detector hy ny (parity_of_wide hx.1 hxf)
  have hl := cluster hμ hcf (state_product hx c f) (state_product hy d g)
    (state_word_inside x c hf) (state_word_outside y d hg)
  have hgo (i : Fin m) : ∀ᶠ t : ℝ in atTop, tsupport ⇑(g i) ⊆ outside (Real.exp (-t)) := by
    obtain ⟨r, hr, hs⟩ := (hg i).exterior
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hr] with t ht
    exact fun _ hh => lt_trans ht (hs hh)
  obtain ⟨t, ht, hn, ⟨hu, hi, hd⟩, ho⟩ := ((eventually_gt_atTop 0).and
    ((hl.eventually_ne (mul_ne_zero hxf hyg)).and
      ((append_windows Δ hg hf hgi hgd hfd).and (eventually_all.mpr hgo)))).exists
  have he (i : Fin n) : tsupport ⇑(dilate Δ t (f i)) ⊆ outside (Real.exp (-t)) := by
    simpa only [mul_one] using dilate_outside Δ t (hf i) (hfo i)
  refine ⟨t, ht, m + n, Fin.append d c, Fin.append g (fun i => dilate Δ t (f i)), hp, hu,
    fun i => Set.subset_inter (append_support ho he i) (hi i), hd, Eq.trans_ne ?_ hn⟩
  unfold sandwich
  apply integral_congr_ae
  filter_upwards [move_ae hcf.1 t x.val] with ω hω
  rw [word_append, word_dilate, hω, Function.comp_apply]
  ring

end StressTensor.IsingIII.RadialSpin.Pseudo
end

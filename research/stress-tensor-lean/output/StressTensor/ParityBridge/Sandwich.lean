module

public import StressTensor.ParityBridge.Main
public import StressTensor.ParityBridge.Cluster
public import StressTensor.Cone.Insertion
public import StressTensor.Color.Append
import Mathlib.Tactic.Ring

/-! Sandwiching two lowest vectors by a paired word. The outer probes for
the first vector are contracted with that vector. The inner probes for
the second vector stay fixed. For all sufficiently large times the two
families are disjoint in the open intervening annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ} {n m : ℕ}
    {c : Fin n → Fin 4} {d : Fin m → Fin 4} {f : Fin n → RealTest} {g : Fin m → RealTest}

theorem state_word_memLp (hx : Lowest hμ hcf x) (c : Fin n → Fin 4) (f : Fin n → RealTest) :
    MemLp (fun ω => x.val ω * word c f ω) 2 μ.toMeasure :=
  (lowest_product hx (word_memLp hμ c f)).ae_eq (.of_forall fun _ => mul_comm _ _)

theorem sandwich_limit (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (c : Fin n → Fin 4) (d : Fin m → Fin 4) (hf : ∀ i, Probe (f i)) (hg : ∀ i, Probe (g i)) :
    Tendsto (fun t => sandwich hcf.1 t x y
      (word (Fin.append d c) (Fin.append g (fun i => dilate Δ t (f i))))) atTop
      (𝓝 ((∫ ω, x.val ω * word c f ω ∂μ.toMeasure) *
        ∫ ω, y.val ω * word d g ω ∂μ.toMeasure)) := by
  refine (cluster hμ hcf (state_word_memLp hx c f) (state_word_memLp hy d g)
    (state_word_inside x c hf) (state_word_outside y d hg)).congr fun t => ?_
  unfold sandwich
  apply integral_congr_ae
  filter_upwards [move_ae hcf.1 t x.val] with ω hω
  rw [word_append, word_dilate, hω, Function.comp_apply]
  ring

theorem eventually_sandwich (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (hc : parity c = parity d) (hf : ∀ i, Probe (f i))
    (hfo : ∀ i, tsupport ⇑(f i) ⊆ outside 1)
    (hfd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hxf : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0)
    (hg : ∀ i, Probe (g i)) (hgi : ∀ i, tsupport ⇑(g i) ⊆ inside 1)
    (hgd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j)))
    (hyg : (∫ ω, y.val ω * word d g ω ∂μ.toMeasure) ≠ 0) :
    ∀ᶠ t : ℝ in atTop, let F := Fin.append g (fun i => dilate Δ t (f i))
      Paired (Fin.append d c) ∧ (∀ i, Probe (F i)) ∧
      (∀ i, tsupport ⇑(F i) ⊆ outside (Real.exp (-t)) ∩ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      sandwich hcf.1 t x y (word (Fin.append d c) F) ≠ 0 := by
  have hgo (i : Fin m) : ∀ᶠ t : ℝ in atTop, tsupport ⇑(g i) ⊆ outside (Real.exp (-t)) := by
    obtain ⟨r,hr,hs⟩ := (hg i).exterior
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hr] with t ht
    exact fun _ hh => lt_trans ht (hs hh)
  have hn := (sandwich_limit hx hy c d hf hg).eventually_ne (mul_ne_zero hxf hyg)
  filter_upwards [hn, append_windows Δ hg hf hgi hgd hfd, eventually_all.mpr hgo]
    with t ht hw ho
  obtain ⟨hp,hi,hd⟩ := hw
  have he (i : Fin n) : tsupport ⇑(dilate Δ t (f i)) ⊆ outside (Real.exp (-t)) := by
    simpa only [mul_one] using dilate_outside Δ t (hf i) (hfo i)
  exact ⟨paired_append hc.symm,hp,fun i => Set.subset_inter (append_support ho he i) (hi i),hd,ht⟩

theorem exists_sandwich (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (hc : parity c = parity d) (hf : ∀ i, Probe (f i))
    (hfo : ∀ i, tsupport ⇑(f i) ⊆ outside 1)
    (hfd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hxf : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0)
    (hg : ∀ i, Probe (g i)) (hgi : ∀ i, tsupport ⇑(g i) ⊆ inside 1)
    (hgd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j)))
    (hyg : (∫ ω, y.val ω * word d g ω ∂μ.toMeasure) ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ (k : ℕ) (e : Fin k → Fin 4) (F : Fin k → RealTest),
      Paired e ∧ (∀ i, Probe (F i)) ∧
      (∀ i, tsupport ⇑(F i) ⊆ outside (Real.exp (-t)) ∩ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      sandwich hcf.1 t x y (word e F) ≠ 0 := by
  obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop 0).and
    (eventually_sandwich hx hy hc hf hfo hfd hxf hg hgi hgd hyg)).exists
  exact ⟨t,ht,m+n,Fin.append d c,Fin.append g (fun i => dilate Δ t (f i)),h⟩

end StressTensor.ParityBridge
end

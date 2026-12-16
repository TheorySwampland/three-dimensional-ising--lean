module

public import UniqueCFT.Lattice.Report.Coarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Loss of dependence of the true single-letter posterior odds on
the distant table. Both the size of the observed set and the observed
letters may differ outside the common box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory Mixing QFTModel.Ising3D Filter Seam
open scoped Classical Topology

variable {ν : CriticalState} {D n : ℕ} {a r ε m : ℝ}
    {A : Type*} [Fintype A] {K : Site → Instrument A}
    {s t : Finset Site} {i : Site}

private theorem weighted_change (K : Site → Instrument A) (ν : CriticalState)
    (s : Finset Site) (x : Site → A) (i : Site) (m : ℝ) (c b : A) :
    weightedMean ν (fun σ => Instrument.likelihood K s x σ * ((K i).kernel σ).mass c)
      (fun σ => m * (((K i).kernel σ).mass b / ((K i).kernel σ).mass c)) =
      m * changeRatio K ν.val s x i c b := by
  unfold weightedMean changeRatio
  rw [← mul_div_assoc, ← integral_const_mul]
  exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _))

theorem Admissible.compare (hK : Admissible ν a r D ε K)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hr' : r < 1/2) (he : 0 ≤ ε)
    (h : ScreensRing ν a r D ε Reach.rate)
    (hs : i ∉ s) (ht : i ∉ t)
    (hS : (around i n).erase i ⊆ s) (hT : (around i n).erase i ⊆ t)
    (x y : Site → A) (hxy : ∀ j ∈ (around i n).erase i, x j = y j)
    (c b : A) (hm : 0 < m) (hfloor : ∀ σ, m ≤ ((K i).kernel σ).mass c) :
    m * |changeRatio K ν.val s x i c b - changeRatio K ν.val t y i c b| ≤
      Reach.budget 0 (box n) (box n) := by
  let Z := around i n
  let w := Function.update y i c
  let L := fun j σ => ((K j).kernel σ).mass (w j)
  let X := Instrument.likelihood K (s \ Z) x
  let Y := Instrument.likelihood K (t \ Z) y
  let f := fun σ => m * (((K i).kernel σ).mass b / ((K i).kernel σ).mass c)
  have hl (j : Site) (_ : j ∈ Z) : CellFactor ν a r D j (L j) ε := hK j (w j)
  have h₁ : (fun σ => X σ * factors Z L σ) =
      (fun σ => Instrument.likelihood K s x σ * ((K i).kernel σ).mass c) :=
    split_compatible _ hs hS x y c hxy
  have h₂ : (fun σ => Y σ * factors Z L σ) =
      (fun σ => Instrument.likelihood K t y σ * ((K i).kernel σ).mass c) :=
    split_compatible _ ht hT y y c (fun _ _ => rfl)
  have hx : 0 < ∫ σ, X σ * factors Z L σ ∂ν.val.toMeasure := by
    rw [h₁]
    exact augmented_pos _ _ _ _ _ _
  have hy : 0 < ∫ σ, Y σ * factors Z L σ ∂ν.val.toMeasure := by
    rw [h₂]
    exact augmented_pos _ _ _ _ _ _
  have lf : SpinLocal (cell D i) f := by
    intro σ τ hστ
    exact congrArg (m * ·) (congrArg₂ (· / ·)
      (hK.locality i b σ τ hστ) (hK.locality i c σ τ hστ))
  have hf (σ) : |f σ| ≤ 1 := by
    have hb := ((K i).kernel σ).positive b
    have hc := ((K i).kernel σ).positive c
    unfold f
    rw [abs_of_pos (mul_pos hm (div_pos hb hc)),
      ← mul_div_assoc, div_le_iff₀ hc, one_mul]
    exact (mul_le_of_le_one_right hm.le (((K i).kernel σ).le_one b)).trans (hfloor σ)
  have hh := Reach.center ha hd hr hr' he h hl (outside_union s t Z D)
    ((hK.likelihood _ x).mono Finset.subset_union_left)
    ((hK.likelihood _ y).mono Finset.subset_union_right)
    (fun _ => (likelihood_positive _ _ _ _).le) (fun _ => (likelihood_positive _ _ _ _).le)
    hx hy lf hf
  change |weightedMean ν (fun σ => X σ * factors Z L σ) f -
    weightedMean ν (fun σ => Y σ * factors Z L σ) f| ≤ _ at hh
  rw [h₁, h₂] at hh
  unfold f at hh
  rw [weighted_change, weighted_change, ← mul_sub, abs_mul, abs_of_pos hm] at hh
  exact hh

/-- Eventual geometric error applies to every pair of observed finite
sets and every compatible assignment on the common neighborhood. -/
theorem Admissible.geometric (hK : Admissible ν a r D ε K)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hr' : r < 1/2) (he : 0 ≤ ε)
    (h : ScreensRing ν a r D ε Reach.rate)
    (i : Site) (c : A) (hm : 0 < m) (hfloor : ∀ σ, m ≤ ((K i).kernel σ).mass c) :
    ∀ᶠ n in atTop, ∀ s t : Finset Site, i ∉ s → i ∉ t →
      (around i n).erase i ⊆ s → (around i n).erase i ⊆ t →
      ∀ x y : Site → A, (∀ j ∈ (around i n).erase i, x j = y j) → ∀ b,
      m * |changeRatio K ν.val s x i c b - changeRatio K ν.val t y i c b| ≤
        216 * (2 : ℝ)^6 * (3/4 : ℝ)^n := by
  filter_upwards [Reach.eventually_geometric 0] with n hn s t hs ht hS hT x y hxy b
  exact (hK.compare ha hd hr hr' he h hs ht hS hT x y hxy c b hm hfloor).trans hn

end UniqueCFT.Report.Instrument
end

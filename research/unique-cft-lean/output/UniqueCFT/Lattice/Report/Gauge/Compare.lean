module

public import UniqueCFT.Lattice.Report.Gauge.Exterior
public import UniqueCFT.Lattice.Report.Gauge.Residual
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Change the whole fine exterior, up to a residual that vanishes as
the finite record grows. All bounds here are in the critical state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open Instrument (likelihood)
open Response.Block (owner owner_mem)

theorem region_cover (hs : 0 < s) (hn : 0 < n) (j : ℕ) :
    region (s*n) (box j) ⊆ region s (box (n*(j+2))) := by
  intro e he
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr
    ⟨owner s e,fine_buffer hs hn (owner_mem hs e) hx hz,owner_mem hs e⟩

theorem record_lower (W : Allowed P D) (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (I : Finset Site) (x : Site → P.menu.A) (σ : SpinConfiguration) :
    m ^ I.card ≤ likelihood W.copies I x σ := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hm.le) fun z _ => hm'.trans (atom_lower W z (x z) σ)

theorem record_upper (W : Allowed P D) (I : Finset Site) (x : Site → P.menu.A)
    (σ : SpinConfiguration) : likelihood W.copies I x σ ≤ 1 :=
  Finset.prod_le_one₀ (fun z _ => ((atom_positive W z (x z)).pos σ).le)
    fun z _ => atom_upper W z (x z) σ

def test (W : Allowed P s) (V : Allowed P (s*n)) (j k : ℕ) (x y : Site → P.menu.A)
    (F : Reading) :=
  weightedMean ν (fun σ => likelihood W.copies (layer n j k) y σ *
    likelihood V.copies (collar j) x σ) F

def remainder (m : ℝ) (n j k : ℕ) :=
  2 * Reach.budget (n*(j+2)) (box k) (box k) / m^(collar j).card

theorem remainder_limit (m : ℝ) (n j : ℕ) :
    Tendsto (remainder m n j) atTop (𝓝 0) := by
  unfold remainder
  simpa only [mul_zero,zero_div] using
    ((Reach.budget_limit (n*(j+2))).const_mul (2:ℝ)).div_const (m^(collar j).card)

variable {W V : Allowed P s} {A : Allowed P (s*n)} {hn : 0 < n}

set_option maxHeartbeats 600000 in
theorem fine_exchange (h : Forecast ν s r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hl : Restart.LetterClose W V δ)
    (A : Allowed P (s*n)) (j k : ℕ) (x y : Site → P.menu.A)
    (hf : Positive (cell (s*n) 0) F) (hu : ∀ σ, F σ ≤ 1) :
    |test W A j (2*k) x y F - test V A j k x y F| ≤
      expense C m * δ * charge (2*n) (3*flux j) + remainder m n j k := by
  let I := layer n j (2*k)
  let S := layer n j k
  let K : Tags P s := fun i => if i ∈ S then V else W
  let Y := likelihood A.copies (collar j) x
  have hy : Positive (region (s*n) (box j)) Y :=
    (record_positive (fun _ => A) x (collar j)).mono (region_mono _ (collar_subset j))
  have ha := layer_away W.pos hn j k
  have hs : S ⊆ I := (Outside.cube (box (n*(j+2)))).mono (by omega : k ≤ 2*k)
  have he (z) (_ : z ∈ I) (hz : z ∉ S) : W = K z := (ite_eq_right hz).symm
  have ht : 0 ≤ 3*flux j := mul_nonneg (by norm_num) (flux_nonneg _)
  have hu₁ := compare_records (K := fun _ => W) (L := K)
    (a := fun z => min (loss (2*n) z) (3*flux j)) h hr hc hm hm' hy hf.support y hs he
    ha.symm (ha.symm.mono_left (region_cell _ (zero_mem j)))
    (fun z hz => by simpa only [K,ite_eq_left hz] using hl)
    (fun z _ => le_min (loss_nonneg _ z) ht)
    (fun z hz H => contrast_layer W.pos hn H A x y hz hf hu)
  have hs' := (charge_summable (show 0 < 2*n by omega) ht).sum_le_tsum S
    (fun z _ => le_min (loss_nonneg _ z) ht)
  have h₁ := hu₁.trans (mul_le_mul_of_nonneg_left hs' (mul_nonneg (expense_nonneg hc _) hδ))
  have h₂ : Disjoint (I \ S) (box k) := by
    refine Finset.disjoint_left.mpr fun i hi hh => ?_
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    exact hn (Finset.mem_sdiff.mpr ⟨hh,(Finset.mem_sdiff.mp hi).2⟩)
  have ht' := region_cover W.pos hn j
  have h₃ := outer_condition V y k (n*(j+2)) (record_positive K y (I \ S))
    (region_disjoint s h₂) (hf.support.mono ((region_cell _ (zero_mem j)).trans ht'))
    (fun σ => by rw [abs_of_pos (hf.pos σ)]; exact hu σ) (hy.mono ht')
    (pow_pos hm (collar j).card) (record_lower A hm hm' _ x) (record_upper A _ x)
  have h₄ (σ) : record K y (I \ S) σ * likelihood V.copies (layer n j k) y σ * Y σ =
      Y σ * record K y I σ := by
    have he' : likelihood V.copies S y = record K y S :=
      record_congr (K := fun _ => V) y fun _ hi => (ite_eq_left hi).symm
    rw [he',record_sdiff K y hs,mul_comm]
  simp only [h₄] at h₃
  have he' : (fun σ => Y σ * record (fun _ => W) y I σ) =
      fun σ => likelihood W.copies I y σ * Y σ := funext fun _ => mul_comm _ _
  rw [he'] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₃)

end UniqueCFT.Report.Gauge
end

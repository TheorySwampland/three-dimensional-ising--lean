module

public import UniqueCFT.Lattice.Report.Gauge.Record
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Conditioning a finite open region on a large surrounding layer.
The bound is used with fixed inner radius and fixed positive lower
bound for the inner likelihood. -/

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

theorem outer_layer (W : Allowed P D) (x : Site → P.menu.A) (k j : ℕ)
    (hx : Positive T X) (hd : Disjoint T (region D (box k)))
    (hf : SpinLocal (region D (box j)) F) (hu : ∀ σ, |F σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * Instrument.likelihood W.copies (box k \ box j) x σ) F -
      weightedMean ν (Instrument.likelihood W.copies (box k \ box j) x) F| ≤
        Reach.budget j (box k) (box k) := by
  let K : Site → Reading := fun z => if z ∈ box j then fun _ => 1 else atom W z (x z)
  have hr : Reach.Ready ν (D:ℝ)⁻¹ P.r D j (Reach.rate/196) (box k) (box k) K := by
    refine Reach.Ready.initial ?_ ?_ ?_
    · intro z _
      by_cases h : z ∈ box j
      · simp only [K,ite_eq_left h]
        exact fun _ _ _ => rfl
      simp only [K,ite_eq_right h]
      exact (atom_positive _ _ _).support
    · intro z _ σ
      by_cases h : z ∈ box j
      · simp [K,h]
      simpa only [K,ite_eq_right h] using ((atom_positive W z (x z)).pos σ).le
    · intro z _ hz
      simp only [K,ite_eq_right hz]
      exact W.admissible z (x z)
  have hh : factors (box k) K = Instrument.likelihood W.copies (box k \ box j) x := by
    have he : box k \ box j = (box k).filter (fun i => i ∉ box j) := by ext; simp
    funext σ
    rw [he,Instrument.likelihood,Finset.prod_filter]
    unfold factors
    refine Finset.prod_congr rfl fun z _ => ?_
    by_cases h : z ∈ box j <;> simp [K,h,atom]
  have h₁ : (fun σ => (1:ℝ) * factors (box k) K σ) = factors (box k) K :=
    funext fun _ => one_mul _
  have hp : Positive (region D (box k \ box j)) (factors (box k) K) := by
    rw [hh]
    exact record_positive (fun _ => W) x _
  have := W.pos
  have hs := Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    W.applies.2.1 hr (fun _ hi => Finset.disjoint_left.mp hd hi)
    hx.support (show SpinLocal T (fun _ => (1:ℝ)) from fun _ _ _ => rfl)
    (fun σ => (hx.pos σ).le) (fun _ => zero_le_one) ((hx.product hp).mass_pos ν)
    (by rw [h₁]; exact hp.mass_pos ν) hf hu
  rw [h₁,hh] at hs
  exact hs

private theorem scalar_bound {a b u v : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hv : |v| ≤ 1) (h₁ : |a*u - b*v| ≤ δ) (h₂ : |a-b| ≤ δ) :
    |u-v| ≤ 2*δ/m := by
  rw [le_div_iff₀ hm,mul_comm,two_mul]
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (hm.trans_le ha),← abs_mul,
    show a*(u-v) = a*u - b*v - (a-b)*v by ring]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans h₂

theorem outer_condition (W : Allowed P D) (x : Site → P.menu.A) (k j : ℕ)
    (hx : Positive T X) (hd : Disjoint T (region D (box k)))
    (hf : SpinLocal (region D (box j)) F) (hu : ∀ σ, |F σ| ≤ 1)
    (hy : Positive (region D (box j)) Y) (hm : 0 < m)
    (hl : ∀ σ, m ≤ Y σ) (hb : ∀ σ, Y σ ≤ 1) :
    |weightedMean ν (fun σ => X σ * Instrument.likelihood W.copies (box k \ box j) x σ * Y σ) F -
      weightedMean ν (fun σ => Instrument.likelihood W.copies (box k \ box j) x σ * Y σ) F| ≤
        2 * Reach.budget j (box k) (box k) / m := by
  have hp := record_positive (fun _ => W) x (box k \ box j)
  have hf' : SpinLocal (region D (box j)) (fun σ => Y σ * F σ) :=
    fun σ τ he => congrArg₂ (· * ·) (hy.support σ τ he) (hf σ τ he)
  have hb' (σ) : |Y σ| ≤ 1 := by rw [abs_of_pos (hy.pos σ)]; exact hb σ
  have hc (σ) : |Y σ * F σ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb' σ)).trans (hu σ)
  have h₁ := outer_layer W x k j hx hd hf' hc
  have h₂ := outer_layer W x k j hx hd hy.support hb'
  refine scalar_bound hm ((hx.product hp).le_mean ν hy.support hl)
    ((hp.product hy).abs_mean ν hf hu) ?_ h₂
  exact ((congrArg abs (congrArg₂ (· - ·) ((hx.product hp).factor ν hy F).symm
    (hp.factor ν hy F).symm))).trans_le h₁

end UniqueCFT.Report.Gauge
end

module

public import UniqueCFT.Lattice.Report.Restart.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for simultaneous dilation of all input readings. The
dependence on an additional even probe is controlled by a numerical
constant, independently of its support or its normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Response
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest}
    {A I : Type} [Fintype A] [Fintype I]
    {α β r m L : ℝ} {N : ℕ}

def Slope (P : Protocol ν p) (L : ℝ) (g : Fin N → RealTest) : Prop :=
  ∀ (i : P.menu.I) (b : P.menu.A) (X : TemperedField),
    ∀ α ∈ Set.Icc (1/2 : ℝ) 2, ∀ β ∈ Set.Icc (1/2 : ℝ) 2,
    |((P.menu.rule i).sensor.read (α • X)).mass b -
      ((P.menu.rule i).sensor.read (β • X)).mass b| ≤
      L * (1 + ∑ j, |X (g j)|) * |α-β|

theorem gauge_change (x : ℝ) (ha : α ∈ Set.Icc (1/2 : ℝ) 2) (hb : β ∈ Set.Icc (1/2 : ℝ) 2) :
    |gauge (α*x) - gauge (β*x)| ≤ 4 * |α-β| := by
  have ha' : 0 < α := lt_of_lt_of_le (by norm_num) ha.1
  have hb' : 0 < β := lt_of_lt_of_le (by norm_num) hb.1
  have hc : |(α+β)/(4*α*β)| ≤ 4 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [ha.2,hb.2,ha.1,hb.1,
      mul_le_mul ha.1 hb.1 (by norm_num) ha'.le]
  have he : gauge (α*x) - gauge (β*x) =
      ((α+β)/(4*α*β)*profile (α*x)*profile (β*x))*(α-β) := by
    unfold gauge profile
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) ((profile_bound _).trans (by norm_num))).trans
    ((mul_le_of_le_one_right (abs_nonneg _) ((profile_bound _).trans (by norm_num))).trans hc))
    (abs_nonneg _)

theorem even_change (f : RealTest) (X : TemperedField) (b : Bool)
    (ha : α ∈ Set.Icc (1/2 : ℝ) 2) (hb : β ∈ Set.Icc (1/2 : ℝ) 2) :
    |((evenSensor f).read (α • X)).mass b -
      ((evenSensor f).read (β • X)).mass b| ≤ 4 * |α-β| := by
  change |(evenLaw (fun _ => α * X f)).mass b - (evenLaw (fun _ => β * X f)).mass b| ≤ _
  cases b
  · simpa only [evenLaw, Bool.false_eq_true, ite_false, sub_sub_sub_cancel_left,
      abs_sub_comm (gauge (β * X f))] using gauge_change (X f) ha hb
  exact gauge_change (X f) ha hb

private theorem read_change {F : Sensor A} (h : F.Regular r m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ (N : ℕ) (g : Fin N → RealTest),
      (∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 r) ∧
      ∀ (b : A) (X : TemperedField) (a b' : ℝ),
        |(F.read (a • X)).mass b - (F.read (b' • X)).mass b| ≤
        C * (∑ j, |X (g j)|) * |a-b'| := by
  obtain ⟨J,hJ,f,K,hf,hK,_,he⟩ := h
  let e := (Fintype.equivFin J).symm
  choose C hC using fun b => (hK b).1
  refine ⟨∑ b, (C b:ℝ), by positivity, Fintype.card J, f ∘ e, fun j => hf (e j), ?_⟩
  intro b X a b'
  have ht (z : ℝ) : F.read (z • X) = K (fun j => z * X (f j)) := he _
  rw [ht,ht,← Real.dist_eq]
  apply ((hC b).dist_le_mul _ _).trans
  simp only [Function.comp_apply]
  rw [mul_assoc,Equiv.sum_comp e (fun j => |X (f j)|)]
  refine mul_le_mul (Finset.single_le_sum (f := fun u => (C u : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_univ _)) ?_ dist_nonneg (by positivity)
  rw [mul_comm]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [Real.dist_eq,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun l => |X (f l)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) (abs_nonneg _)

theorem slope_controls {F : I → Sensor A} (h : ∀ i, (F i).Regular r m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ (N : ℕ) (g : Fin N → RealTest),
      (∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 r) ∧
      ∀ (i : I) (b : A) (X : TemperedField) (a b' : ℝ),
        |((F i).read (a • X)).mass b - ((F i).read (b' • X)).mass b| ≤
        C * (∑ j, |X (g j)|) * |a-b'| := by
  choose C hC M g hg hu using fun i => read_change (h i)
  let J := Σ i, Fin (M i)
  let e := (Fintype.equivFin J).symm
  let G := fun j : J => g j.1 j.2
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), Fintype.card J,
    G ∘ e, fun j => hg (e j).1 (e j).2, ?_⟩
  intro i b X a b'
  have he : (∑ j, |X ((G ∘ e) j)|) = ∑ k, ∑ j, |X (g k j)| :=
    (Equiv.sum_comp e (fun j => |X (G j)|)).trans (Fintype.sum_sigma _)
  rw [he]
  exact (hu i b X a b').trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (Finset.single_le_sum (f := C) (fun k _ => hC k) (Finset.mem_univ i))
    (Finset.single_le_sum (f := fun k => ∑ j, |X (g k j)|) (fun _ _ => by positivity)
      (Finset.mem_univ i)) (by positivity) (Finset.sum_nonneg fun k _ => hC k))
      (abs_nonneg _))

theorem slope_append {F : Sensor A} {G : Sensor Bool} {f : RealTest}
    {g : Fin N → RealTest} (hL : 0 ≤ L) (X : TemperedField) (b : (A × Bool) × Bool)
    (h : |((F.together G).read (α • X)).mass (b.1.1,b.2) -
      ((F.together G).read (β • X)).mass (b.1.1,b.2)| ≤ L * (∑ j, |X (g j)|) * |α-β|)
    (ha : α ∈ Set.Icc (1/2 : ℝ) 2) (hb : β ∈ Set.Icc (1/2 : ℝ) 2) :
    |(((F.together (evenSensor f)).together G).read (α • X)).mass b -
     (((F.together (evenSensor f)).together G).read (β • X)).mass b| ≤
      (L+4) * (1 + ∑ j, |X (g j)|) * |α-β| := by
  let Q := F.together G
  let a := (b.1.1,b.2)
  let E := evenSensor f
  have he (Y : TemperedField) :
      (((F.together E).together G).read Y).mass b =
        (Q.read Y).mass a * (E.read Y).mass b.1.2 := by
    exact mul_right_comm _ _ _
  rw [he,he]
  apply (abs_sub_le _ ((Q.read (β • X)).mass a * (E.read (α • X)).mass b.1.2) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  have hm {B : Type} [Fintype B] (q : Law B) (b : B) : |q.mass b| ≤ 1 :=
    (abs_of_pos (q.positive b)).trans_le (q.le_one b)
  apply (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hm _ _)).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) (hm _ _)).trans (even_change _ _ _ ha hb))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    have hs : 0 ≤ ∑ j, |X (g j)| := by positivity
    linarith only [hs,hL]) (abs_nonneg _)

end UniqueCFT.Report.Restart
end

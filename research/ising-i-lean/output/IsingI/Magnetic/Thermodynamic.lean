module

public import IsingI.Magnetic.Response
public import IsingI.Wall.Translate
import NonzeroQFT.AtlasUpperCubeGeometry

/-!
# The homogeneous-field limit

On a finite domain the response at any point is bounded by the centered
response on a translated containing cube. Conversely every point of a
large cube outside a fixed-width boundary strip dominates the central
response on a cube of that width. Their means have the same limit.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- Central spin of the free cube at the homogeneous field. -/
def center (h : ℝ) (n : ℕ) :=
  DSS.mean (Wall.J (box n)) (fun _ => h) ⟨0, by simp [box, Fintype.mem_piFinset]⟩

/-- Thermodynamic magnetization, obtained by free-box exhaustion. -/
def homogeneous (h : ℝ) : ℝ := ⨆ n, center h n

/-- Spatial mean of the spin expectations at the homogeneous field. -/
def boxMean (h : ℝ) (n : ℕ) : ℝ := mean (D := box n) (fun _ => 1) h

theorem boxMean_eq (h : ℝ) (n : ℕ) :
    boxMean h n =
      (∑ x : ↥(box n), DSS.mean (Wall.J (box n)) (fun _ => h) x) / ((box n).card : ℝ) := by
  simp only [boxMean, mean, RandomCurrent.Graph.fieldMean, ← Wall.J_eq, mul_one, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem box_card_pos (n : ℕ) : 0 < ((box n).card : ℝ) := by
  rw [box_card_cast]
  positivity

theorem center_bddAbove (h : ℝ) : BddAbove (Set.range (center h)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (DSS.mean_lt_one _ _ _).le

variable {h : ℝ}

private theorem translate_le {D E : Finset Site} (hh : 0 ≤ h) (z : Site)
    (hz : ∀ x ∈ D, x + z ∈ E) (x : ↥D) (y : ↥E) (hxy : x.val + z = y.val) :
    DSS.mean (Wall.J D) (fun _ => h) x ≤ DSS.mean (Wall.J E) (fun _ => h) y := by
  have he : (⟨x.val + z, hz _ x.property⟩ : ↥E) = y := Subtype.ext hxy
  rw [← he]
  exact Wall.translate_mean_le z hz (fun _ => hh) (fun _ => hh) (fun _ => le_rfl) x

theorem center_mono (hh : 0 ≤ h) : Monotone (center h) := by
  intro n m hnm
  refine translate_le hh 0 ?_ _ _ (zero_add _)
  intro x hx
  rw [add_zero]
  exact mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hnm)

theorem tendsto_center (hh : 0 ≤ h) :
    Tendsto (center h) atTop (𝓝 (homogeneous h)) :=
  tendsto_atTop_ciSup (center_mono hh) (center_bddAbove h)

/-- Domination at an arbitrary point of any finite free subdomain. -/
theorem finite_le_homogeneous (hh : 0 ≤ h) (D : Finset Site) (x : ↥D) :
    DSS.mean (Wall.J D) (fun _ => h) x ≤ homogeneous h := by
  let n := D.sup fun y => latticeRadius (y - x.val)
  apply le_trans _ (le_ciSup (center_bddAbove h) n)
  refine translate_le hh (-x.val) ?_ _ _ (add_neg_cancel _)
  intro y hy
  rw [← sub_eq_add_neg]
  exact mem_box_iff_latticeRadius_le.mpr
    (Finset.le_sup (f := fun t => latticeRadius (t - x.val)) hy)

theorem boxMean_le_homogeneous (hh : 0 ≤ h) (n : ℕ) :
    boxMean h n ≤ homogeneous h := by
  rw [boxMean_eq, div_le_iff₀ (box_card_pos n)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun (x : ↥(box n)) _ =>
    finite_le_homogeneous hh _ x
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm] using he

/-- Translate the central point to every site at least `k` layers away
from the boundary. -/
theorem center_le_interior (hh : 0 ≤ h) (n k : ℕ) :
    ((box n).card : ℝ) * center h k ≤
      ∑ x : ↥(box (n+k)), DSS.mean (Wall.J (box (n+k))) (fun _ => h) x := by
  have hsub : box n ⊆ box (n+k) := fun x hx => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hx).trans (Nat.le_add_right n k))
  let e (x : ↥(box n)) : ↥(box (n+k)) := ⟨x.val, hsub x.property⟩
  have he : Function.Injective e := fun _ _ heq => Subtype.ext (congrArg (fun x : ↥(box (n+k)) => x.val) heq)
  rw [show ((box n).card : ℝ) * center h k = ∑ _x : ↥(box n), center h k by simp]
  apply Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) _
    (fun x _ _ => DSS.mean_nonneg _ (Wall.J_nonneg _) _ (fun _ => hh) x)
  intro x _
  refine translate_le hh x.val ?_ _ _ (zero_add _)
  intro w hw
  have hx := x.property
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hw ⊢
  intro i
  specialize hx i
  specialize hw i
  rw [Pi.add_apply]
  constructor <;> omega

private theorem tendsto_card_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => ((box n).card : ℝ) / ((box (n+k)).card : ℝ)) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have ht := tendsto_const_nhds (x := 2 * (k : ℝ)) |>.div_atTop hd
  have ha := (ht.const_add 1).inv₀ (by norm_num)
  have hp := ha.pow 3
  simp only [add_zero, inv_one, one_pow] at hp
  apply hp.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [box_card_cast, box_card_cast, Nat.cast_add, ← div_pow]
  congr 1
  have h : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  field_simp
  ring

/-- Spatial averages tend to the very same limit as the central spin. -/
theorem tendsto_boxMean (hh : 0 ≤ h) :
    Tendsto (boxMean h) atTop (𝓝 (homogeneous h)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    Eventually.of_forall fun n => (boxMean_le_homogeneous hh n).trans_lt hb⟩
  obtain ⟨k, hk⟩ := (lt_ciSup_iff (center_bddAbove h)).mp ha
  have ht := (tendsto_card_ratio k).mul_const (center h k)
  rw [one_mul] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_const_lt hk)
  refine eventually_atTop.mpr ⟨N+k, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ n)
  apply (hN m (by omega)).trans_le
  rw [boxMean_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (center_le_interior hh m k) (box_card_pos _).le

end IsingI.Magnetic
end

module

public import UniqueCFT.Lattice.Report.Seam.Face
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Split the seam according to the face, the transverse coordinate, its
side of the joint and a strip along the one remaining coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Classical

abbrev Label := Site × Fin 3 × Fin 3 × Bool × ℕ

def labels (s : ℝ) : Finset Label :=
  box 2 ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (⌊4 / s⌋₊ + 1)

def side (s : ℝ) (b : Bool) (u : ℝ) : Prop :=
  if b then 1/2 - 3*s ≤ u ∧ u ≤ 1/2 else -(1/2) ≤ u ∧ u ≤ -(1/2) + 3*s

def InStrip (s : ℝ) (v : Fin 3 → ℝ) (l : Label) : Prop :=
  let (z,i,j,b,n) := l
  v i = z i ∧ side s b (v j - z j) ∧
    ∀ k, k ≠ i → k ≠ j → (n : ℝ)*s ≤ v k + 2 ∧ v k + 2 ≤ (n+1 : ℝ)*s

variable {a s r : ℝ} {D : ℕ} {A : Finset Site}

theorem labels_bound (hs : 0 < s) (hs' : s ≤ 1) :
    ((labels s).card : ℝ) * s ≤ 11250 := by
  have hf := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity : 0 ≤ 4 / s))
  have hb : ((box 2).card : ℝ) = 125 := by
    exact (box_card_cast 2).trans (by norm_num)
  simp only [labels, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, hb]
  linarith

private theorem side_exists {u : ℝ} (hl : 1/2 - 3*s ≤ r) (hu : r < |u|) (hv : |u| ≤ 1/2) :
    ∃ b, side s b u := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu hv
    exact ⟨true, (hl.trans hu.le), hv⟩
  · rw [abs_of_nonpos h] at hu hv
    exact ⟨false, by change -(1/2) ≤ u ∧ u ≤ -(1/2) + 3*s; constructor <;> linarith⟩

private theorem side_sub {u v : ℝ} {b : Bool} (hu : side s b u) (hv : side s b v) :
    |u - v| ≤ 3*s := by
  rw [abs_le]
  cases b <;> simp only [side, Bool.false_eq_true, ite_true, ite_false] at hu hv <;>
    constructor <;> linarith

theorem strip_diameter {v w : Fin 3 → ℝ} {l : Label} (hs : 0 < s)
    (hv : InStrip s v l) (hw : InStrip s w l) : ‖v - w‖ ≤ 3*s := by
  rcases l with ⟨z,i,j,b,n⟩
  rcases hv with ⟨hvi,hvj,hv⟩
  rcases hw with ⟨hwi,hwj,hw⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3*s)).mpr
  intro k
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hi : k = i
  · rw [hi, hvi, hwi, sub_self, abs_zero]
    positivity
  by_cases hj : k = j
  · rw [hj, ← sub_sub_sub_cancel_right (v j) (w j) (z j : ℝ)]
    exact side_sub hvj hwj
  have hvk := hv k hi hj
  have hwk := hw k hi hj
  rw [abs_le]
  constructor <;> linarith

private theorem third : ∀ i j : Fin 3, i ≠ j →
    ∃ k, ∀ t : Fin 3, t ≠ i → t ≠ j → t = k := by decide

theorem in_strip (ha : 0 < a) (hd : a * (D : ℝ) = 1) (hs : 0 < s)
    (hr : 0 < r) (hl : 1/2 - 3*s ≤ r)
    (hp : ∀ z : Site, latticeRadius z = 2 → translate (D • z) (Annulus.core r a) ⊆ A)
    {x : Site} (hx : x ∈ Transfer.shell 0 (2*D) \ A) :
    ∃ l ∈ labels s, InStrip s (latticePoint a x) l := by
  obtain ⟨z,i,j,hz,hij,hi,hj,hc⟩ := shell_seam ha hd hr hp hx
  obtain ⟨b,hb⟩ := side_exists hl hj hc
  obtain ⟨k,hk⟩ := third i j hij
  let y := latticePoint a x k
  have hy : |y| ≤ 2 := (norm_le_pi_norm (latticePoint a x) k).trans_eq
    (shell_norm ha hd (Finset.mem_sdiff.mp hx).1)
  rw [abs_le] at hy
  let n := ⌊(y+2)/s⌋₊
  have hn : n ≤ ⌊4/s⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
  refine ⟨(z,i,j,b,n), ?_, hi, hb, ?_⟩
  · have hm : z ∈ box 2 := mem_box_iff_latticeRadius_le.mpr hz.le
    simp [labels, hm, Nat.lt_succ_of_le hn]
  intro t hti htj
  rw [hk t hti htj]
  change (n : ℝ)*s ≤ y + 2 ∧ y + 2 ≤ (n+1 : ℝ)*s
  exact ⟨(le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (by linarith) hs.le)),
    ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((y+2)/s))).le⟩

end UniqueCFT.Report.Seam
end

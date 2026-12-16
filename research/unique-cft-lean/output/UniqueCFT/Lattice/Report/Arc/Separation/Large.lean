module

public import UniqueCFT.Lattice.Report.Arc.Separation.Average
public import UniqueCFT.Lattice.Report.Arc.Separation.Cases
import Mathlib.Tactic.Linarith

/-! For a box much larger than the displacement one must not
multiply a separation error by its total variation. Instead all the
finite readings are compared with their limiting values at the
scale of the box itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}
    {F G F' G' : ι → Local A Y} {j m : ι → ℕ} {v : ι → Site}

theorem approximate_single (h : Solved w a q T) (hj : Short s j) (x e : ι → Site → Y)
    (hm : ∀ i, delay h * (m i+1) ≤ j i) (hs : near s j)
    (hf : ∀ i, ReadsBox (m i) (F' i)) (hF : s.coarse.Rows F')
    (he : s.Rows (fun i => F i - F' i)) :
    s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (F i)) := by
  have ht := (observed_bound w a q T hj x e he).sub ((he.map h.continuous).value x)
  refine (ht.add (finite_error h hm hs x e hf hF)).congr fun i => ?_
  change discrepancy w a q T (j i) (x i) (e i) (F i - F' i) + _ = _
  rw [←discrepancy_add,sub_add_cancel]

theorem approximate_pair (h : Solved w a q T) (hj : Short s j) (x e : ι → Site → Y)
    (hm : ∀ i, delay h * (m i+1) ≤ j i) (hs : near s j)
    (hf : ∀ i, ReadsBox (m i) (F' i)) (hg : ∀ i, ReadsBox (m i) (G' i))
    (hF : s.coarse.Rows F') (hG : s.coarse.Rows G')
    (he : s.Rows (fun i => F i - F' i)) (hk : s.Rows (fun i => G i - G' i)) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i) -
      eval (x i) (limitPair (reverse w a q T) (F i) (G i))) := by
  have h₀ : s.coarse.Rows G := (hk.slow.add hG).congr fun _ => sub_add_cancel _ _
  have h₁ : s.coarse.Rows F := (he.slow.add hF).congr fun _ => sub_add_cancel _ _
  have ht : s.Rows (fun i => prod A Y (F i) (G i) - prod A Y (F' i) (G' i)) := by
    refine ((he.prod h₀).add (hk.left hF)).congr fun i => ?_
    simp only [map_sub,LinearMap.sub_apply,sub_add_sub_cancel]
  have h₂ := approximate_single h hj x e hm hs (fun i => (hf i).prod (hg i)) (hF.prod hG) ht
  have h₃ := (approximate_single h hj x e hm hs hf hF he).mul
    (observed_bound w a q T (s := s.coarse) hj x e h₀)
  have h₄ := (approximate_single h hj x e hm hs hg hG hk).left ((h₁.map h.continuous).value x)
  exact ((h₂.sub h₃).sub h₄).congr fun i => (bias w a q T _ _ _ (F i) (G i)).symm

theorem large_box (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hj : ∀ i, 2*delay h * (latticeRadius (v i)+1) ≤ j i)
    (J V : Local A Y) (x e : ι → Site → Y) :
    (spatial.pull v).Value
      (fun i => connected w a q T (j i) (x i) (e i) J (shiftA A Y (v i) V)) := by
  let r := fun i => latticeRadius (v i)
  let k := fun i => j i/(2*delay h)
  let m := fun i => r i+k i
  have hd := delay_pos h
  have hp : 0 < 2*delay h := Nat.mul_pos (by decide) hd
  have hr (i) : r i+1 ≤ k i := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_comm _ _).trans_le (hj i))
  have hm (i) : delay h * (m i+1) ≤ j i := by
    have hh : m i+1 ≤ 2*k i := by unfold m; have := hr i; omega
    exact (Nat.mul_le_mul_left _ hh).trans ((show delay h * (2*k i) = (2*delay h)*k i
      by rw [Nat.mul_comm 2 (delay h),Nat.mul_assoc]).trans_le (Nat.mul_div_le _ _))
  have hn : near (diagonal j) k := by
    refine ⟨(2*delay h:ℕ),by positivity,fun i => ?_⟩
    have h₁ := Nat.mod_add_div (j i) (2*delay h)
    have h₂ := Nat.mod_lt (j i) hp
    have he : 1+j i ≤ 2*delay h*(1+k i) := by
      rw [Nat.mul_add,Nat.mul_one]
      unfold k
      omega
    change 1+(j i:ℝ) ≤ _
    exact_mod_cast he
  have hl (i) : r i ≤ j i := (Nat.le_add_right (r i) 1).trans
    ((hr i).trans (Nat.div_le_self _ _))
  have hv : Short (diagonal j) (fun i => latticeRadius (v i)) := (diagonal_short j).mono hl
  have ht := approximate_pair h (diagonal_short j) x e hm (diagonal_near j)
    (F := fun _ => J) (G := fun i => shiftA A Y (v i) V)
    (F' := fun i => truncate a (k i) J)
    (G' := fun i => shiftA A Y (v i) (truncate a (k i) V))
    (fun i y z hyz => truncate_reads a (k i) J y z fun t ht =>
      hyz t (mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp ht).trans
        (Nat.le_add_left _ _))))
    (fun i => (truncate_reads a (k i) V).translate (v i) le_rfl)
    (truncated_rows _ a k J) ((truncated_rows _ a k V).translate hv)
    (trim_error a hn J) (by simpa only [map_sub] using (trim_error a hn V).translate hv)
  have hd' := ht.transfer (t := spatial.pull v) rfl (fun i =>
    add_le_add_right (Nat.cast_le.mpr (hl i)) _)
  have hh := ((pair h hc ho J V).pull v).value x
  exact (hd'.add hh).congr fun _ => sub_add_cancel _ _

end UniqueCFT.Report.Arc.Separation
end

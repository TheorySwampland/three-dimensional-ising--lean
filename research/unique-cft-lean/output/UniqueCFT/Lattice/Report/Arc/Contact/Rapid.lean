module

public import UniqueCFT.Lattice.Report.Arc.Contact.Local
public import UniqueCFT.Lattice.Report.Arc.Far.Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional derivative of an invisible marked input vanishes
to every power of the cutoff radius. This permits symmetry averaging
before reintroducing the two propagation operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open scoped TensorProduct Topology Classical

variable {A B Y H U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup U] [Module ℝ U]
    {b : Null.Base A} {c : Null.Base B} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {V : Local B Y} {J : Local A Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

def factor (n m j : ℕ) : ℝ := (n:ℝ)^(m*(j+1))

theorem factor_bound (n m : ℕ) :
    (size n).coarse.Bound (fun i => factor n m i.1) := by
  refine Separation.Scale.coarse_iff.mpr ⟨m,(n:ℝ)^m,by positivity,fun i => ?_⟩
  rw [factor,abs_of_nonneg (by positivity),Nat.mul_add,Nat.mul_one,pow_add,mul_comm,
    Nat.mul_comm m,pow_mul,extent]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)) _

omit [FiniteDimensional ℝ B] [Fintype Y] in
theorem factor_rows {X : Index → Local B Y} (h : (size n).Rows X) (m : ℕ) :
    (size n).Rows (fun i => factor n m i.1 • X i) := by
  intro l p
  simp only [map_smul,map_smul_eq_mul,Real.norm_eq_abs]
  exact (h l p).left (factor_bound n m).abs

omit [FiniteDimensional ℝ B] in
theorem dot_fast (D : Differential A B) (hn : 2 ≤ n) (hJ : J ∈ extended b w a q)
    (m : ℕ) (l : B →ₗ[ℝ] ℝ) (p : ℕ) :
    Tendsto (fun j => gauge p (coefficient l
       (factor n m j • D.dot.rTensor _ (project b w a q (n^j) J)))) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := Far.finite_extended hJ (m+1) p (l.comp D.dot)
  refine squeeze_zero (fun _ => apply_nonneg _ _) ?_
    ((tendsto_const_nhds (x := (n:ℝ)^m*C)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Rigidity.Profile.base_one hn)))
  intro j
  rw [le_div_iff₀' (scale_pos hn _),map_smul,map_smul_eq_mul,Real.norm_eq_abs,
    coefficient_apply,factor,abs_of_nonneg (by positivity)]
  have h := hb (n^j)
  rw [Nat.cast_pow] at h
  have hi := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)^j)
      (le_add_of_nonneg_left zero_le_one) (m+1)) (apply_nonneg _ _)).trans h)
    (by positivity : 0 ≤ (n:ℝ)^m)
  refine le_trans (le_of_eq ?_) hi
  rw [Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm m j,pow_mul,pow_succ]
  ring

theorem local_fast (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    (hJ : J ∈ extended b w a q) (l : Mark B H →ₗ[ℝ] ℝ) (m : ℕ) :
    Tendsto (fun j => (n:ℝ)^(m*j) * l (L (D.dot.rTensor _ J +
      prod B Y (D.project.toLinearMap.rTensor _ J) (insertions V (taper hn j 0)))))
      atTop (𝓝 0) := by
  let r := D.project.toLinearMap.rTensor _ q
  let J₀ := D.project.toLinearMap.rTensor _ J
  let F := fun j => D.dot.rTensor _ J + prod B Y J₀ (insertions V (taper hn (j+1) 0))
  let W := fun j => D.dot.rTensor _ (project b w a q (n^j) J)
  let P := fun j => project c w a r (n^j)
  let X := fun j => W j - P j (F j)
  let E := fun i : Index => correction (P i.1) J₀ V (taper hn (i.1+1) 0) i.2
  have he : (size n).Rows E := correction_rows hn c w a r (project_extended c D hJ) V
  have hs (j : ℕ) (u : B →ₗ[ℝ] ℝ) (x : Site → Y) :
      HasSum (fun i => u (eval x (factor n m j • E (j,i))))
        (u (eval x (factor n m j • X j))) := by
    simp only [LinearMap.map_smul_of_tower,map_smul,smul_eq_mul]
    exact (correction_sum b c D w a q (n^j) J hV (taper hn (j+1) 0) u x).mul_left _
  have hw := read_limit hL (f := fun j => factor n m j • W j) (dot_fast D hn hJ m) l
  have hx := read_limit hL (f := fun j => factor n m j • X j)
    (series_limit hn (factor_rows he m) hs) l
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := hw.sub hx
  rw [sub_zero] at ht
  refine ht.congr fun j => ?_
  have hp : L (F j) = L (P j (F j)) := by
    simpa only [Arc.shift_zero] using Far.replace_shift hr hz (n^j) 0 (F j)
  change l (L (factor n m j • W j)) - l (L (factor n m j • (W j - P j (F j)))) =
    factor n m j * l (L (F j))
  rw [smul_sub,map_sub,map_sub,sub_sub_cancel,LinearMap.map_smul_of_tower,← hp,map_smul,smul_eq_mul]

theorem interior_change (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    {M M' : Mark A U →ₗ[A] Local A Y}
    (hM : ∀ u, M u - M' u ∈ extended b w a q) (u : Mark A U)
    (l : Mark B H →ₗ[ℝ] ℝ) (m : ℕ) :
    Tendsto (fun j => (n:ℝ)^(m*j) * l (L (Far.interior D M u V (taper hn j 0)) -
      L (Far.interior D M' u V (taper hn j 0)))) atTop (𝓝 0) := by
  refine (local_fast hn c hr hV hL hz (hM u) l m).congr fun j => ?_
  simp only [Far.interior_apply,map_sub,LinearMap.sub_apply,map_add]
  congr 1
  abel

end UniqueCFT.Report.Arc.Contact
end

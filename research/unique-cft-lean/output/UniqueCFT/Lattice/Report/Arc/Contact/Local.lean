module

public import UniqueCFT.Lattice.Report.Arc.Contact.Correction
public import UniqueCFT.Lattice.Report.Arc.Contact.Series
public import UniqueCFT.Lattice.Report.Arc.ReadLimit
import Mathlib.Tactic.Positivity

/-! The derivative of an invisible observable has zero marked reading
once its local density insertion is included. The conditional box has
radius one block scale below the chosen cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open scoped TensorProduct Topology Classical

variable {A B Y H : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base A} {c : Null.Base B} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {V : Local B Y} {J : Local A Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

theorem project_extended (c : Null.Base B) (D : Differential A B)
    (hJ : J ∈ extended b w a q) :
    D.project.toLinearMap.rTensor _ J ∈ extended c w a (D.project.toLinearMap.rTensor _ q) := by
  intro l
  have he (j : ℕ) := projection b c D w a q j J
  change (fun j => coefficient l
    (project c w a (D.project.toLinearMap.rTensor _ q) j (D.project.toLinearMap.rTensor _ J)))
      ∈ (localRapid Y).sequences
  simp only [← he,coefficient_apply]
  exact hJ (l.comp D.project.toLinearMap)

omit [FiniteDimensional ℝ B] in
theorem dot_limit (D : Differential A B) (hn : 2 ≤ n) (hJ : J ∈ extended b w a q)
    (l : B →ₗ[ℝ] ℝ) (p : ℕ) :
    Tendsto (fun j => gauge p (coefficient l (D.dot.rTensor _ (project b w a q (n^j) J))))
      atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := Far.finite_extended hJ 1 p (l.comp D.dot)
  simp only [coefficient_apply]
  refine squeeze_zero (fun _ => apply_nonneg _ _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Rigidity.Profile.base_one hn)))
  intro j
  rw [le_div_iff₀' (scale_pos hn _)]
  have hh := hb (n^j)
  rw [pow_one,Nat.cast_pow] at hh
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (apply_nonneg _ _)).trans hh

theorem local_limit (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    (hJ : J ∈ extended b w a q) (l : Mark B H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (L (D.dot.rTensor _ J +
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
      HasSum (fun i => u (eval x (E (j,i)))) (u (eval x (X j))) :=
    correction_sum b c D w a q (n^j) J hV (taper hn (j+1) 0) u x
  have hw := read_limit hL (f := W) (dot_limit D hn hJ) l
  have hx := read_limit hL (f := X) (series_limit hn he hs) l
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := hw.sub hx
  rw [sub_zero] at ht
  refine ht.congr fun j => ?_
  have hp : L (F j) = L (P j (F j)) := by
    simpa only [Arc.shift_zero] using Far.replace_shift hr hz (n^j) 0 (F j)
  change l (L (W j)) - l (L (W j - P j (F j))) = l (L (F j))
  rw [map_sub,map_sub,sub_sub_cancel,← hp]

theorem connection_limit (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    {M : Mark A H →ₗ[A] Local A Y} (hM : ∀ x, M x ∈ extended b w a q)
    (x : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (connection D L M V (taper hn j 0) x)) atTop (𝓝 0) := by
  refine slot_test (fun j => connection D L M V (taper hn j 0)) ?_ x l
  intro v u
  simp only [connection,LinearMap.comp_apply,covariant_pure]
  exact local_limit hn c hr hV hL hz (hM _) u

end UniqueCFT.Report.Arc.Contact
end

module

public import StressTensor.Ward.Multilinear
public import StressTensor.Ward.Observed

/-! Replace magnetic legs in order. This identity applies inside a
covariance even when all the varying legs share a noise copy. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open StressTensor.Affine (Space)

variable {m : ℕ}
  (v w : Fin m → Site → ℝ) (D : Finset Site) (b : Site → ℝ)

def blend (n : ℕ) (i : Fin m) := if i.val < n then v i else w i

def changed (i j : Fin m) := if j = i then v i - w i else blend v w i.val j

def magneticPolynomial (y : Space D) :=
  polynomial (fun i => detector D b (v i)) Finset.univ y

theorem magnetic_step (i : Fin m) (y : Space D) :
    magneticPolynomial (blend v w (i.val+1)) D b y -
      magneticPolynomial (blend v w i.val) D b y =
        magneticPolynomial (changed v w i) D b y := by
  apply polynomial_slot (Finset.mem_univ i)
  · intro j hj
    have he : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [blend, he]
  · intro j hj
    simp only [changed, ite_eq_right hj]
  · simp only [blend, Nat.lt_succ_self, ite_eq_left, lt_self_iff_false, ite_false, changed,
      detector_sub]

theorem magnetic_difference (y : Space D) :
    magneticPolynomial v D b y - magneticPolynomial w D b y =
      ∑ i, magneticPolynomial (changed v w i) D b y := by
  let F (n : ℕ) := magneticPolynomial (blend v w n) D b y
  have h₀ : blend v w 0 = w := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  have hm : blend v w m = v := funext fun i => ite_eq_left i.isLt
  calc
    _ = F m - F 0 := by unfold F; rw [h₀,hm]
    _ = ∑ i ∈ Finset.range m, (F (i+1) - F i) := (Finset.sum_range_sub F m).symm
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i)]
      exact Finset.sum_congr rfl fun i _ => magnetic_step v w D b i y

theorem sample_difference (x : Affine.Sample D) :
    sample D b v x - sample D b w x = ∑ i, sample D b (changed v w i) x :=
  magnetic_difference v w D b _

theorem observed_difference (σ : SpinConfiguration) (x : Noise D) :
    observed D b v σ x - observed D b w σ x = ∑ i, observed D b (changed v w i) σ x :=
  magnetic_difference v w D b _

end StressTensor.Ward
end

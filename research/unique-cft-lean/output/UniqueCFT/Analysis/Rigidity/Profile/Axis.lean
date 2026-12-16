module

public import UniqueCFT.Analysis.Rigidity.Profile.Kernel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The repeated coordinate jets are the ordinary derivatives along
the corresponding lines, at every separated point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set
open scoped Topology

variable {ι V : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : ℕ} {U : Set (Point ι)} {g : Data ι V}
    {x : Point ι}

omit [Fintype ι] in
theorem axis_single (i : ι) : axis i = Pi.single i 1 := by
  funext j
  rw [Pi.single_apply]
  rfl

theorem Regular.axis_deriv (h : Regular b g U) (l : List ι) (i : ι) {t : ℝ}
    (hx : x+t • Pi.single i 1 ∈ U) :
    HasDerivAt (fun s : ℝ => field b g l (x+s • Pi.single i 1))
      (field b g (i::l) (x+t • Pi.single i 1)) t := by
  have hu : HasDerivAt (fun s : ℝ => x+s • Pi.single i 1) (axis i) t := by
    simpa only [one_smul,axis_single] using!
      ((hasDerivAt_id' t).smul_const (Pi.single i (1:ℝ))).const_add x
  have he := (h.hasFDeriv hx l).comp_hasDerivAt t hu
  rw [gradient_axis] at he
  exact he

theorem Regular.axis_iterate (h : Regular b g U) (ho : IsOpen U) (p : ℕ) (i : ι)
    {t : ℝ} (hx : x+t • Pi.single i 1 ∈ U) :
    iteratedDeriv p (fun s : ℝ => field b g [] (x+s • Pi.single i 1)) t =
      field b g (List.replicate p i) (x+t • Pi.single i 1) := by
  induction p generalizing t with
  | zero => simp
  | succ p ih =>
    have hc : Continuous (fun s : ℝ => x+s • Pi.single i 1) := by fun_prop
    have he : iteratedDeriv p (fun s : ℝ => field b g [] (x+s • Pi.single i 1)) =ᶠ[𝓝 t]
        (fun s : ℝ => field b g (List.replicate p i) (x+s • Pi.single i 1)) :=
      (hc.continuousAt.eventually (ho.mem_nhds hx)).mono fun _ hz => ih hz
    rw [iteratedDeriv_succ,he.deriv_eq,List.replicate_succ]
    exact (h.axis_deriv _ _ hx).deriv

theorem Scheme.axis_iterate [CompleteSpace V] {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    (h : Scheme b δ C f) (hx : x ∈ δ.region) (p : ℕ) (i : ι) :
    iteratedDeriv p (fun t : ℝ => kernel b C f (x+t • Pi.single i 1)) 0 =
      field b (normalized C f) (List.replicate p i) x := by
  simpa only [zero_smul,add_zero,kernel] using! h.regular.axis_iterate δ.region_open p i
    (x := x) (t := 0) (by simpa only [zero_smul,add_zero] using hx)

end UniqueCFT.Rigidity.Profile
end

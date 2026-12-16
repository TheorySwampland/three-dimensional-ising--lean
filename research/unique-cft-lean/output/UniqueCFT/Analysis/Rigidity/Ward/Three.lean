module

public import UniqueCFT.Analysis.Rigidity.Ward.Dilation
public import UniqueCFT.Analysis.Rigidity.Ward.Reciprocity
public import UniqueCFT.Analysis.Rigidity.Ward.Regulated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Dilation on two- and three-point configurations, with the first
point at the origin. The differentiation mark is fixed by the flow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config separation extend place)
open Real (exp exp_pos)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D : E →L[ℝ] E} {w : E}
    {p z : Position}

theorem flow_fixed (hw : D w = 0) (s : ℝ) : flow D s w = w := by
  have hd (t : ℝ) : HasDerivAt (fun u => flow D u w) 0 t := by
    simpa only [hw,map_zero] using flow_vector D t w
  simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0

theorem pair_scale (p : Position) (a : ℝ) : a • pairAt p = pairAt (a • p) := by
  funext i
  by_cases hi : i.1 = 0 <;> simp [pairAt,hi]

theorem triple_scale (p z : Position) (a : ℝ) :
    a • extend (pairAt p) z = extend (pairAt (a • p)) (a • z) := by
  rw [← pair_scale]
  funext i
  rcases i with ⟨_|j,k⟩ <;> rfl

theorem pair_valid (hp : p ≠ 0) : pairAt p ∈ (separation (Fin 2)).region := by
  change 0 < Profile.least (pairAt p)
  obtain ⟨i,j,hij,he⟩ := Profile.least_eq (pairAt p)
  rw [he]
  fin_cases i <;> fin_cases j <;> simp_all [norm_pos_iff]

theorem triple_valid (hp : p ≠ 0) (hz : z ≠ 0) (hne : z ≠ p) :
    extend (pairAt p) z ∈ (separation (Option (Fin 2))).region := by
  change 0 < Profile.least (extend (pairAt p) z)
  obtain ⟨i,j,hij,he⟩ := Profile.least_eq (extend (pairAt p) z)
  rw [he,dist_pos]
  rcases i with _|i <;> rcases j with _|j
  · exact (hij rfl).elim
  · fin_cases j <;> simp_all [Profile.place_some,Profile.place_none]
  · fin_cases i <;> simp_all [Profile.place_some,Profile.place_none,Ne.symm hne,Ne.symm hz]
  have hp' : 0 < (separation (Fin 2)).val (pairAt p) := pair_valid hp
  exact dist_pos.mp (hp'.trans_le (Profile.le_separation_iff.mp le_rfl i j
    (fun h => hij (congrArg some h))))

omit [CompleteSpace E] in
theorem pair_flow (D : E →L[ℝ] E) (s : ℝ) (v u : E) :
    flow D s ∘ ![v,u] = ![flow D s v,flow D s u] := by
  funext i
  fin_cases i <;> rfl

theorem triple_flow (hw : D w = 0) (s : ℝ) (v u : E) :
    flow D s ∘ extendSlots ![v,u] w = extendSlots ![flow D s v,flow D s u] w := by
  funext i
  cases i with
  | none => exact flow_fixed hw s
  | some i => exact congrFun (pair_flow D s v u) i

theorem pair_dilation {K : Kernel (Fin 2) E V}
    (hk : WardLaw D K) (hs : ∀ y ∈ (separation (Fin 2)).region, Joint K y)
    (hp : p ≠ 0) (v u : E) (s : ℝ) :
    K (pairAt (exp s • p)) ![v,u] =
      exp (-6*s) • K (pairAt p) ![flow D s v,flow D s u] := by
  have he := dilation_scale hk hs (pair_valid hp) ![v,u] s
  rw [pair_scale,pair_flow] at he
  norm_num at he
  rwa [neg_mul]

theorem triple_dilation {K : Kernel (Option (Fin 2)) E V}
    (hk : WardLaw D K) (hs : ∀ y ∈ (separation (Option (Fin 2))).region, Joint K y)
    (hw : D w = 0) (hp : p ≠ 0) (hz : z ≠ 0) (hne : z ≠ p) (v u : E) (s : ℝ) :
    exp (9*s) • K (extend (pairAt (exp s • p)) (exp s • z)) (extendSlots ![v,u] w) =
      K (extend (pairAt p) z) (extendSlots ![flow D s v,flow D s u] w) := by
  have he := dilation_scale hk hs (triple_valid hp hz hne) (extendSlots ![v,u] w) s
  rw [triple_scale,triple_flow hw] at he
  norm_num at he
  rw [he,smul_smul,← Real.exp_add]
  ring_nf
  simp

end UniqueCFT.Rigidity.Ward
end

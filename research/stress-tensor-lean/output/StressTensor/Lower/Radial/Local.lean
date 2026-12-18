module

public import StressTensor.Mollifier.Jet
import Mathlib.Analysis.Normed.Operator.Basic

/-! Finite-order linear readings restricted to traceless symmetric tests
on one compact set. A continuous extension on finite jets allows use of
the mollifier argument without requiring any data at magnetic contacts. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mollifier (Jet jet jet_sub jet_bound support_sub test_sub)

/-- The test domain of a separated traceless response. -/
structure Test (K : Set (Point 2)) (H : Point 2 → Tensor) : Prop where
  smooth : IsTensorTest H
  support : tsupport H ⊆ K
  trace : ∀ x, (H x).trace = 0

/-- A finite-order bound and linearity entirely within the stated domain. -/
structure Local (L : (Point 2 → Tensor) → ℝ) (K : Set (Point 2)) (N : ℕ) : Prop where
  sub : ∀ H G, Test K H → Test K G → ∀ c : ℝ, L (fun x => H x - c • G x) = L H - c * L G
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ H, Test K H → ∀ b : ℝ, 0 ≤ b →
    (∀ (i j : Fin 3) (n : ℕ), n ≤ N → ∀ x : Point 2,
      ‖iteratedFDeriv ℝ n (fun y => H y i j) x‖ ≤ b) → |L H| ≤ C * b

variable {H G : Point 2 → Tensor} {L : (Point 2 → Tensor) → ℝ} {K : Set (Point 2)} {N : ℕ}

theorem Test.zero (K : Set (Point 2)) : Test K 0 :=
  ⟨⟨HasCompactSupport.zero,fun _ => Matrix.isSymm_zero,fun _ _ => contDiff_const⟩,
    by simp,fun _ => Matrix.trace_zero _ _⟩

theorem Test.sub (hH : Test K H) (hG : Test K G) (c : ℝ) :
    Test K (fun x => H x - c • G x) := by
  refine ⟨test_sub hH.smooth hG.smooth c, support_sub hH.support hG.support c,fun x => ?_⟩
  rw [Matrix.trace_sub, Matrix.trace_smul, hH.trace,hG.trace,smul_zero,sub_zero]

theorem Local.zero (h : Local L K N) : L 0 = 0 := by
  have he := h.sub _ _ (Test.zero K) (Test.zero K) 1
  simp only [one_smul,sub_self,one_mul] at he
  exact he

theorem Local.of_order (ho : Mollifier.Order L K N) (hl : Mollifier.Linear L) :
    Local L K N := by
  obtain ⟨C,hC,hb⟩ := ho
  exact ⟨fun H G hH hG => hl H G hH.smooth hG.smooth,
    C,hC,fun H hH => hb H hH.smooth hH.support⟩

private theorem Local.jet_form [CompactSpace K] (h : Local L K N) :
    ∃ T : Jet K N →L[ℝ] ℝ, ∀ H, ∀ hH : Test K H, T (jet K N hH.smooth) = L H := by
  let A := {H : Point 2 → Tensor // Test K H}
  let _ : Nonempty A := ⟨⟨0, Test.zero K⟩⟩
  let J : A → Jet K N := fun a => jet K N a.property.smooth
  obtain ⟨C,_,hb⟩ := h.bound
  have he (a b : A) (c : ℝ) : ∃ d : A, J d = J a - c • J b ∧ L d = L a - c * L b :=
    ⟨⟨_,a.property.sub b.property c⟩, jet_sub K N a.property.smooth b.property.smooth c,
      h.sub _ _ a.property b.property c⟩
  have hn (a : A) : |L a| ≤ C * ‖J a‖ :=
    hb _ a.property _ (norm_nonneg _) (jet_bound a.property.smooth a.property.support)
  obtain ⟨T,hT⟩ := Mollifier.extend J (fun a => L a) he hn
  exact ⟨T, fun H hH => hT ⟨H,hH⟩⟩

private theorem op_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) : ∃ C, 0 < C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := T.bound

theorem Local.extend (h : Local L K N) (hK : IsCompact K) :
    ∃ L' : (Point 2 → Tensor) → ℝ, Mollifier.Linear L' ∧ Mollifier.Order L' K N ∧
      ∀ H, Test K H → L' H = L H := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T,hT⟩ := h.jet_form
  let L' : (Point 2 → Tensor) → ℝ := fun H => if hH : IsTensorTest H then T (jet K N hH) else 0
  have he (H) (hH : IsTensorTest H) : L' H = T (jet K N hH) := dite_eq_left hH
  refine ⟨L',?_,?_,fun H hH => (he H hH.smooth).trans (hT H hH)⟩
  · intro H G hH hG c
    rw [he _ (test_sub hH hG c),he H hH,he G hG,jet_sub,map_sub,map_smul,smul_eq_mul]
  obtain ⟨C,hC,hbnd⟩ := op_bound (E := Jet K N) T
  refine ⟨C,hC.le,fun H hH _ b hb hd => ?_⟩
  rw [he H hH, ← Real.norm_eq_abs]
  refine (hbnd _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => (pi_norm_le_iff_of_nonneg hb).mpr
    fun j => (pi_norm_le_iff_of_nonneg hb).mpr fun n => (ContinuousMap.norm_le _ hb).mpr ?_
  exact fun x => hd i j n.val (Nat.le_of_lt_succ n.isLt) x.val

end StressTensor.Lower.Radial
end

module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryPacket

/-! Simultaneously translating the two sides of a fixed spatial
insertion gives precisely the real-time phase of its leading variable.
Multiplication by a time cutoff reduces to scalar multiplication of
the corresponding joint vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology InnerProductSpace ContDiff

variable {m : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}
    {c b : ℝ} (J : Insertion) (h : Pair E R)

theorem shift_cancel (s : ℝ) (ψ : Test 2 m) :
    timeShiftSchwartzNPoint (d := 2) (-s) (timeShiftSchwartzNPoint (d := 2) s ψ) = ψ := by
  apply SchwartzMap.ext
  intro x
  rw [timeShiftSchwartzNPoint_apply, timeShiftSchwartzNPoint_apply, ← physical_time_vec,
    ← physical_time_vec, neg_smul]
  exact congrArg ψ (funext fun i => by abel)

theorem Insertion.motion (f : RealTest) (s : ℝ) (hc : 0 < c) (hb : 0 < b)
    (ψ : Test 2 m) :
    h.joint (m+1) (J.test f s s c b ψ) = (timeGroup R Diamond.time).U s
      (h.joint (m+1) (J.test f s 0 c b (timeShiftSchwartzNPoint (d := 2) (-s) ψ))) := by
  rw [timeGroup_apply, physical_time_vec, h.translation_time]
  refine h.joint_congr fun ξ hξ => ?_
  rw [physics_shift, J.formula _ _ _ hc hb _ _ hξ, J.formula _ _ _ hc hb _ _ hξ,
    insertFrequency, insertFrequency, physics_shift, totalTail_head]
  have he : realPhase s (ξ 0 0 + totalTail (Fin.tail ξ)) *
      realPhase (-s) (totalTail (Fin.tail ξ)) = realPhase s (ξ 0 0) := by
    rw [realPhase, realPhase, realPhase, ← Complex.exp_add,
      Complex.ofReal_add, Complex.ofReal_neg]
    congr 1
    ring
  rw [← he, show realPhase 0 (ξ 0 0) = 1 by simp [realPhase]]
  ring

theorem Insertion.cut (f g : RealTest) (s t : ℝ) (hc : 0 < c) (hb : 0 < b)
    (ψ : Test 2 m) (a : ℝ) (ha : ∀ x : Point 2, x 0 = s → g x = a * f x) :
    h.joint (m+1) (J.test g s t c b ψ) = a • h.joint (m+1) (J.test f s t c b ψ) := by
  rw [← Complex.coe_smul, ← map_smul]
  refine h.joint_congr fun ξ hξ => ?_
  have hs (y : Fin 2 → ℝ) : spatial g s y = (a : ℂ) * spatial f s y := by
    rw [spatial, spatial, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [ha _ (Fin.cons_zero _ _), Complex.ofReal_mul]
    ring
  rw [map_smul, smul_apply, smul_eq_mul, J.formula _ _ _ hc hb _ _ hξ,
    J.formula _ _ _ hc hb _ _ hξ, insertFrequency, insertFrequency, hs]
  ring

theorem exists_time_cut {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ g : RealTest, HasCompactSupport (g : Point 2 → ℝ) ∧
      ∀ x : Point 2, g x = a (x 0) * f x := by
  let k : Point 2 → ℝ := fun x => a (x 0) * f x
  have hk : ContDiff ℝ ∞ k :=
    (ha.comp (show ContDiff ℝ ∞ (fun x : Point 2 => x 0) by fun_prop)).mul f.smooth'
  have hs : HasCompactSupport k := HasCompactSupport.mul_left hf
  exact ⟨hs.toSchwartzMap hk, hs, fun _ => rfl⟩

end UniqueCFT.GNS.Spectrum.Wick
end

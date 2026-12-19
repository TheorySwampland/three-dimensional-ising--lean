module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Chain
public import StressTensor.IsingIII.RealTime.Chain.Heat
import UniqueCFT.Conformal.Domain.WordTensor

/-! Magnetic words on the two sides of a cut. Translating the cut
preserves both time gaps. Reflecting the earlier word exchanges its
gaps and reverses the order of its letters. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place foot)
open RealTime.Chain (Between magnetic magnetic_adjoint)
open scoped InnerProductSpace

private theorem reverse_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : List (E →L[ℂ] E)) (x y : E) :
    ⟪(L.reverse.map fun A => A.adjoint).prod x, y⟫_ℂ = ⟪x, L.prod y⟫_ℂ := by
  induction L generalizing x with
  | nil => rfl
  | cons A L ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.prod_cons]
    change ⟪(L.reverse.map fun B => B.adjoint).prod (A.adjoint x), y⟫_ℂ =
      ⟪x, A (L.prod y)⟫_ℂ
    rw [ih, ContinuousLinearMap.adjoint_inner_left]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ} {n : ℕ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p)

private theorem magnetic_congr {x y : Place} {s t d e : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) (he : 0 < e)
    (hxy : x = y) (hsd : s = d) (hte : t = e) :
    magnetic h ha M x hs ht = magnetic h ha M y hd he := by
  subst y d e
  rfl

variable (X : Config 2 n) (b : Fin (n+1) → ℝ) (hb : Between X (Equiv.refl _) b) {c : ℝ}

/-- Translate the first cut to the origin to obtain a positive-time word. -/
theorem magnetic_after (hc : b 0 = c) :
    Magnetic.vector h (fun i : Fin n => X i - c • Radial.axis 0) =
      (List.ofFn fun i : Fin n => magnetic h ha M (foot (X i))
        (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)).prod (GNS.vacuum R) := by
  let Y : Config 2 n := fun i => X i - c • Radial.axis 0
  let d : Fin (n+1) → ℝ := fun i => b i - c
  have hy (i : Fin n) : Y i 0 = X i 0 - c := by simp [Y, Radial.axis]
  have hd : Between Y (Equiv.refl _) d := by
    intro i
    rw [Equiv.refl_apply, hy]
    exact ⟨sub_lt_sub_right (hb i).1 c, sub_lt_sub_right (hb i).2 c⟩
  have h₀ : d 0 = 0 := by simp [d, hc]
  refine (Magnetic.vector_eq_chain h ha M Y d hd h₀).trans ?_
  apply congrArg (fun F : Fin n → GNS.space R →L[ℂ] GNS.space R =>
    (List.ofFn F).prod (GNS.vacuum R))
  funext i
  refine magnetic_congr h ha M _ _ _ _ ?_ ?_ ?_
  · ext j
    simp [Y, Radial.axis, Diamond.Domain.Magnetic.Plane.foot]
  · change Y i 0 - d i.castSucc = X i 0 - b i.castSucc
    rw [hy]
    exact sub_sub_sub_cancel_right _ _ _
  · change d i.succ - Y i 0 = b i.succ - X i 0
    rw [hy]
    exact sub_sub_sub_cancel_right _ _ _

/-- Reflect the word before the final cut into positive time, then
move its reversed adjoint product to the right of the inner product. -/
theorem magnetic_before (hc : b (Fin.last n) = c) (v : GNS.space R) :
    ⟪Magnetic.vector h (fun i : Fin n => Wick.timeMirror.motion (X i.rev - c • Radial.axis 0)), v⟫_ℂ =
      ⟪GNS.vacuum R, (List.ofFn fun i : Fin n => magnetic h ha M (foot (X i))
        (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)).prod v⟫_ℂ := by
  let Y : Config 2 n := fun i => Wick.timeMirror.motion (X i.rev - c • Radial.axis 0)
  let d : Fin (n+1) → ℝ := fun i => c - b i.rev
  have hy (i : Fin n) : Y i 0 = c - X i.rev 0 := by
    simp [Y, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection,
      Radial.axis, neg_sub]
  have hd : Between Y (Equiv.refl _) d := by
    intro i
    rw [Equiv.refl_apply, hy]
    dsimp only [d]
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨sub_lt_sub_left (hb i.rev).2 c, sub_lt_sub_left (hb i.rev).1 c⟩
  have h₀ : d 0 = 0 := by simp [d, hc]
  let F (i : Fin n) := magnetic h ha M (foot (Y i))
    (sub_pos.mpr (hd i).1) (sub_pos.mpr (hd i).2)
  let G (i : Fin n) := magnetic h ha M (foot (X i))
    (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)
  have he (i : Fin n) : F i = (G i.rev).adjoint := by
    unfold F G
    rw [magnetic_adjoint]
    refine magnetic_congr h ha M _ _ _ _ ?_ ?_ ?_
    · ext j
      simp [Y, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection,
        Radial.axis, Diamond.Domain.Magnetic.Plane.foot]
    · change Y i 0 - d i.castSucc = b i.rev.succ - X i.rev 0
      rw [hy]
      dsimp only [d]
      rw [Fin.rev_castSucc, sub_sub_sub_cancel_left]
    · change d i.succ - Y i 0 = X i.rev 0 - b i.rev.castSucc
      rw [hy]
      dsimp only [d]
      rw [Fin.rev_succ, sub_sub_sub_cancel_left]
  change ⟪Magnetic.vector h Y, v⟫_ℂ = ⟪GNS.vacuum R, (List.ofFn G).prod v⟫_ℂ
  rw [Magnetic.vector_eq_chain h ha M Y d hd h₀,
    ← reverse_adjoint (List.ofFn G) (GNS.vacuum R) v, GNS.reverse_ofFn, List.map_ofFn]
  change ⟪(List.ofFn F).prod (GNS.vacuum R), v⟫_ℂ = _
  rw [show F = (fun A : GNS.space R →L[ℂ] GNS.space R => A.adjoint) ∘
    (fun i : Fin n => G i.rev) from funext he]

#check @magnetic_after
#print axioms magnetic_after
#check @magnetic_before
#print axioms magnetic_before

end StressTensor.IsingIII.OPE.Buffered.Tube
end

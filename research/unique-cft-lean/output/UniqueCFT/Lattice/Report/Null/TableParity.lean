module

public import UniqueCFT.Lattice.Report.Null.Localized
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Relabeling a table and reflecting its site indices preserve every
localization bound, since reflection preserves each centered box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {A : Type}

theorem box_negative {i : Site} {m : ℕ} (hi : i ∈ box m) : -i ∈ box m := by
  apply mem_box_iff_latticeRadius_le.mpr
  simpa only [latticeRadius,Pi.neg_apply,Int.natAbs_neg] using mem_box_iff_latticeRadius_le.mp hi

def tableMotion (u : Site → Site) (hu : ∀ m i, i ∈ box m → u i ∈ box m)
    (φ : A → A) : Module.End ℝ (localized A) where
  toFun f := ⟨fun x => f.val (φ ∘ x ∘ u),by
    refine localized_iff.mpr (fun p => ?_)
    obtain ⟨C,hC,hf,h⟩ := localized_iff.mp f.property p
    exact ⟨C,hC,fun x => hf _,fun m x y he =>
      h m _ _ (fun i hi => congrArg φ (he (u i) (hu m i hi)))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tableSpin (φ : A → A) : Module.End ℝ (localized A) := tableMotion id (fun _ _ h => h) φ

def tableInvert (φ : A → A) : Module.End ℝ (localized A) :=
  tableMotion Neg.neg (fun _ _ => box_negative) φ

theorem tableSpin_apply (φ : A → A) (f : localized A) (x : Site → A) :
    (tableSpin φ f).val x = f.val (φ ∘ x) := rfl

theorem tableInvert_apply (φ : A → A) (f : localized A) (x : Site → A) :
    (tableInvert φ f).val x = f.val (φ ∘ x ∘ Neg.neg) := rfl

theorem tableSpin_twice {φ : A → A} (h : Function.Involutive φ) (f : localized A) :
    tableSpin φ (tableSpin φ f) = f := by
  exact Subtype.ext (funext fun x => congrArg f.val (funext fun i => h (x i)))

theorem tableInvert_twice {φ : A → A} (h : Function.Involutive φ) (f : localized A) :
    tableInvert φ (tableInvert φ f) = f := by
  refine Subtype.ext (funext fun x => congrArg f.val (funext fun i => ?_))
  change φ (φ (x (- -i))) = x i
  rw [neg_neg,h]

theorem tableSpin_invert {φ ψ : A → A} (h : Function.Commute ψ φ) (f : localized A) :
    tableSpin φ (tableInvert ψ f) = tableInvert ψ (tableSpin φ f) :=
  Subtype.ext (funext fun x => congrArg f.val (funext fun i => h (x (-i))))

end UniqueCFT.Report.Null
end

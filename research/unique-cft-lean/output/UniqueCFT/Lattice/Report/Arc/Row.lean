module

public import UniqueCFT.Lattice.Report.Null.RapidMap
public import UniqueCFT.Lattice.Report.Speed.Screen

/-! A single real coordinate of a sequence of finite posterior
kernels. The polynomial loss in a bounded reading is allowed to
depend on the coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped Classical Topology

abbrev Row (Y : Type) :=
  ℕ → (Site → Y) → (Site → Y) → ((Site → Y) → ℝ) →ₗ[ℝ] ℝ

variable {Y : Type}

def Decays (M : ℕ) (F : Row Y) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, M*(m+1) ≤ j →
    ∀ (x e e' : Site → Y) (f : (Site → Y) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(j:ℝ))^p * |F (j+1) x e f - F j x e' f| ≤ C

structure Regular (M : ℕ) (F : Row Y) : Prop where
  pos : 0 < M
  localAt : ∀ j e f, Reads (box j) (fun x => F j x e f)
  growth : ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x e f, (∀ y, |f y| ≤ 1) →
    |F j x e f| ≤ C*(1+(j:ℝ))^d
  decay : Decays M F

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

structure Limit (M : ℕ) (F : Row Y) (G : Module.End ℝ ↥(localized Y)) : Prop where
  continuous : Continuous G
  limit : ∀ (f : ↥(localized Y)) x e,
    Filter.Tendsto (fun j => F j x e f.val) Filter.atTop (𝓝 ((G f).val x))
  rapid : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, M*(m+1) ≤ j →
    ∀ (x e : Site → Y) (f : ↥(localized Y)), Reads (box m) f.val →
      (∀ y, |f.val y| ≤ 1) → (1+(j:ℝ))^p * |F j x e f.val - (G f).val x| ≤ C

end UniqueCFT.Report.Arc
end

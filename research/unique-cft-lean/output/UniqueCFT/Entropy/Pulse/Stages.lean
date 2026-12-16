module

public import UniqueCFT.Entropy.Pulse.Budget
public import UniqueCFT.Entropy.Pulse.Passage

/-!
# Independent subdivisions for successive one-sided moves

After the integrated comparison of a single rail, keep the entire
local segment as the opening. The empty remainder supplies an exact
step. The approximation meshes for the other rail or the other end
of the comparison can therefore be unrelated.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s} {i j : ι × κ}

/-- One of the two rails is stationary. Motions are required on the
two limiting segment algebras, but not on the unbounded exterior. -/
structure SingleChange (a : Placement r) (b : Placement s) (i j : ι × κ) where
  side : Bool
  first : i.1 ≤ j.1
  second : i.2 ≤ j.2
  unchanged : r.moving (!side) i.1 = r.moving (!side) j.1
  unchanged' : s.moving (!side) i.2 = s.moving (!side) j.2
  motion : Motion H
  fixes : motion Ω = Ω
  initial : conjugate motion (a.segment i.1) = b.segment i.2
  final : conjugate motion (a.segment j.1) = b.segment j.2
  local_steps : LocalAlterations a b i j

/-- Two segment descriptions in a common frame supply one motion
for both endpoints of the change. -/
def SingleChange.of_frame (side : Bool) (h₁ : i.1 ≤ j.1) (h₂ : i.2 ≤ j.2)
    (e₁ : r.moving (!side) i.1 = r.moving (!side) j.1)
    (e₂ : s.moving (!side) i.2 = s.moving (!side) j.2)
    (u v : Motion H) (hu : u Ω = Ω) (hv : v Ω = Ω)
    (P Q : VonNeumannAlgebra H)
    (hP : a.segment i.1 = conjugate u P) (hQ : a.segment j.1 = conjugate u Q)
    (kP : b.segment i.2 = conjugate v P) (kQ : b.segment j.2 = conjugate v Q)
    (e : LocalAlterations a b i j) : SingleChange a b i j where
  side := side
  first := h₁
  second := h₂
  unchanged := e₁
  unchanged' := e₂
  motion := v * u⁻¹
  fixes := by
    have he : u⁻¹ Ω = Ω := (congrArg (u⁻¹ : Motion H) hu).symm.trans (u.symm_apply_apply _)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, he, hv]
  initial := by rw [hP,kP,conjugate_mul,conjugate_inv]
  final := by rw [hQ,kQ,conjugate_mul,conjugate_inv]
  local_steps := e

def ChangePath (a : Placement r) (b : Placement s) :=
  Relation.EqvGen (fun i j => Nonempty (SingleChange a b i j))

namespace ChangePath

theorem four {x k y : ι × κ} (h₁ : SingleChange a b x i) (h₂ : SingleChange a b k x)
    (h₃ : SingleChange a b k y) (h₄ : SingleChange a b y j) : ChangePath a b i j :=
  .trans _ _ _ (.symm _ _ (.trans _ _ _ (.rel _ _ ⟨h₂⟩) (.rel _ _ ⟨h₁⟩)))
    (.trans _ _ _ (.rel _ _ ⟨h₃⟩) (.rel _ _ ⟨h₄⟩))

theorem finite (h : ChangePath a b i j) (v : Vacuum Ω) :
    finiteLoss a b i ↔ finiteLoss a b j := by
  induction h with
  | rel _ _ he => exact he.some.local_steps.finite v
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

variable [TopologicalSpace.SeparableSpace H]

theorem exact_steps (h : ChangePath a b i j) (v : Vacuum Ω) (z : EmptyTest H)
    (ha : Cyclic a.start Ω) (hb : Cyclic b.start Ω) (hi : finiteLoss a b i) :
    Relation.EqvGen (Matched a b) i j := by
  induction h with
  | rel _ _ he =>
    obtain ⟨o⟩ := he
    exact .rel _ _ (o.local_steps.matched v z ha hb hi o.side o.first o.second o.unchanged
      o.unchanged' o.motion o.fixes o.initial o.final)
  | refl => exact .refl _
  | symm _ _ h ih => exact .symm _ _ (ih ((finite h v).mpr hi))
  | trans _ _ _ h _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ hi) (ih₂ ((finite h v).mp hi))

end ChangePath
end UniqueCFT.Entropy.PulseWord.Algebra
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k b : ℝ}
    {s : Speed R h τ k} {u : Frames N Ω h τ k} {c : DiskSeam u R}
    {V : RailMotion N Ω R} {d : RailSchedule N Ω R} {v : Vacuum Ω}

def Stages (c : DiskSeam u R) (V : RailMotion N Ω R) (s : Speed R h τ k)
    (d : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {p q : Path}, Path.endpoint p = Path.endpoint q → ∀ l r l' r' : Path,
    Path.Straight (l++p++r) → Path.Straight (l'++p++r') →
    ∃ (A B : Type) (_ : Preorder A) (_ : Preorder B)
      (x : Deformation c V s l p q r A) (y : Deformation c V s l' p q r' B),
      ChangePath (x.placement d v) (y.placement d v) (x.first, y.first) (x.last, y.last)

theorem Stages.synchronized (hpair : Stages c V s d v) (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hd : TubeDuality N s) (he : Extension N Ω R h τ k) :
    Synchronized c V s d v := by
  have hf := he.finite c v
  have ha : Approximable (N.alg ∅) := by
    have h := spatial_approximable (c.cuts.test_left [])
    rwa [pathArm_nil] at h
  let z := EmptyTest.of_net N ha
  intro p q hp l r l' r' hw hw'
  obtain ⟨A,B,hA,hB,x,y,hxy⟩ := hpair hp l r l' r' hw hw'
  have hx := ((x.insertion d v hr hg hf hd hp hw).readings c.cuts v hf).1
  have hy := ((y.insertion d v hr hg hf hd hp hw').readings c.cuts v hf).1
  exact ⟨A,B,hA,hB,x,y,LocalAlterations.of_chain (hxy.exact_steps v z
    (c.station V l p r).initial (c.station V l' p r').initial ⟨hx,hy⟩)⟩

end UniqueCFT.Entropy.Pulse
end

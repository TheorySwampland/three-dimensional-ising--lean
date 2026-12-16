module

public import UniqueCFT.Lattice.Report.Spatial.Action

/-! The finite letter action commutes with spin reversal and preserves
the magnetic mark. Each slot of the same protocol uses this action. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {G : Type} [Group G] [Fintype G]
    {r R V ε K : ℝ} {L : Response.Functional}

structure MenuAction (D : Action G) (M : Menu ν p L r R V ε K) where
  act : G →* Equiv.Perm M.A
  flip : ∀ g, Function.Commute (act g) M.flip
  mark : ∀ g b, M.mark (act g b) = M.mark b
  sensor : ∀ g i X b, ((M.rule i).sensor.read ((D.motion g).rigid.sample X)).mass (act g b) =
    ((M.rule i).sensor.read X).mass b

theorem MenuAction.symmetric {D : Action G} {P : Protocol ν p} (M : MenuAction D P.menu)
    (g : G) : Symmetric P (D.motion g) (M.act g) :=
  ⟨M.mark g,M.sensor g⟩

def orient (G A : Type) [Group G] :
    G →* Equiv.Perm (((G × A) × Bool) × Bool) where
  toFun g := (((Equiv.mulLeft g).prodCongr (Equiv.refl A)).prodCongr
    (Equiv.refl Bool)).prodCongr (Equiv.refl Bool)
  map_one' := by
    apply Equiv.ext
    intro x
    change (((1*x.1.1.1,x.1.1.2),x.1.2),x.2) = _
    rw [one_mul]
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change ((((g*h)*x.1.1.1,x.1.1.2),x.1.2),x.2) = _
    rw [mul_assoc]
    rfl

end UniqueCFT.Report.Spatial
end

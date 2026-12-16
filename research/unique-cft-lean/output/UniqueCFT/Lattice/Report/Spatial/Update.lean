module

public import UniqueCFT.Lattice.Report.Spatial.Motion

/-! Every spatially symmetric kernel remains symmetric through a
true block transition, at every value of the scalar gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D Coupling Lift Response.Block Restart
open scoped Classical

variable {A : Type} [Fintype A] {ν : CriticalState} {p : NormalizationTest}
    {P : Protocol ν p} {n : ℕ} {g : Motion} {φ : Equiv.Perm P.menu.A}

def Invariant (g : Motion) (φ : Equiv.Perm A) (K : Kernel A) : Prop :=
  ∀ X b, (K (g.rigid.sample X)).mass (φ b) = (K X).mass b

theorem Symmetric.block (h : Symmetric P g φ) (hn : Odd n) (i : P.menu.I) (t : ℝ)
    (x : Table n P.menu.A) (b : P.menu.A) :
    ((P.menu.rule i).block n t P.menu.mark (g.table φ hn x)).mass (φ b) =
      ((P.menu.rule i).block n t P.menu.mark x).mass b := by
  have hs := h.sensor i (tableField n t P.menu.mark x) b
  rw [← g.reading φ hn x h.mark t] at hs
  simp only [Formula.sensor,Sensor.windows,Formula.block,tableField_apply] at hs ⊢
  exact hs

theorem Invariant.product {g : Motion} {φ : Equiv.Perm A} {K : Kernel A}
    (h : Invariant g φ K) (hn : Odd n) (X : TemperedField) (x : Table n A) :
    (Lift.product K n (g.rigid.sample X)).mass (g.table φ hn x) =
      (Lift.product K n X).mass x := by
  symm
  refine Fintype.prod_equiv (g.index hn) _ _ fun j => ?_
  rw [g.table_apply]
  change (K (Coupling.shift (latticePoint 1 j.val) X)).mass (x j) =
    (K (Coupling.shift (latticePoint 1 (g.site j.val)) (g.rigid.sample X))).mass (φ (x j))
  rw [g.shift_sample,h]

theorem Symmetric.after (h : Symmetric P g φ) (hn : Odd n) (i : P.menu.I) (hp : 0 < n)
    (Δ t : ℝ) {K : Kernel P.menu.A} (hk : Invariant g φ K) :
    Invariant g φ (Lift.after P i K n hp Δ t) := by
  intro X b
  rw [Lift.after,Lift.after,g.fine_sample,Law.bind_mass,Law.bind_mass,Law.mean,Law.mean]
  symm
  refine Fintype.sum_equiv (g.table φ hn) _ _ fun x => ?_
  rw [hk.product,h.block]

end UniqueCFT.Report.Spatial
end

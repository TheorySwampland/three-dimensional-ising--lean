module

public import UniqueCFT.Lattice.Report.Restart.Step
public import UniqueCFT.Lattice.Report.Lift.Interior
public import UniqueCFT.Field.Coupling.RigidLaw

/-! A rigid lattice symmetry acts on physical sites, the odd centered
block and the table reading. Keeping the gain arbitrary here allows it
to depend on the incoming posterior at every step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling Lift Response.Block Restart
open scoped Classical

def central : Rigid where
  Q := -1
  orthogonal := by simp
  shift := 0

@[simp] theorem central_apply (x : Point 2) : central.motion x = -x := by
  simp [Rigid.motion_apply,central,Matrix.neg_mulVec]

structure Motion where
  rigid : Rigid
  site : Equiv.Perm Site
  map_sub : ∀ x y, rigid.motion (x-y) = rigid.motion x - rigid.motion y
  map_smul : ∀ (c : ℝ) x, rigid.motion (c • x) = c • rigid.motion x
  point : ∀ a i, rigid.motion (latticePoint a i) = latticePoint a (site i)
  cell : ∀ {n : ℕ}, Odd n → ∀ i, site i ∈ Seam.cell n 0 ↔ i ∈ Seam.cell n 0

private theorem negative_cell {n : ℕ} (hn : Odd n) {i : Site} (h : i ∈ Seam.cell n 0) :
    -i ∈ Seam.cell n 0 := by
  obtain ⟨m,rfl⟩ := hn
  refine Seam.mem_cell.mpr fun j => ?_
  have hj := Seam.mem_cell.mp h j
  simp only [smul_zero,sub_zero,Pi.neg_apply] at hj ⊢
  omega

def inversion : Motion where
  rigid := central
  site := Equiv.neg _
  map_sub := by intro x y; simp [sub_eq_add_neg,add_comm]
  map_smul := by intro c x; simp
  point := by
    intro a i
    rw [central_apply]
    funext j
    simp [latticePoint]
  cell := by
    intro n hn i
    exact ⟨fun h => by simpa using negative_cell hn (i := -i) h,negative_cell hn⟩

variable {A : Type} {ν : CriticalState} {p : NormalizationTest}
    {P : Protocol ν p} {n : ℕ} {K : Kernel P.menu.A}

namespace Motion

variable (g : Motion)

def index (hn : Odd n) : Equiv.Perm (Index n) where
  toFun i := ⟨g.site i.val,(g.cell hn _).mpr i.property⟩
  invFun i := ⟨g.site.symm i.val,(g.cell hn _).mp (by rw [Equiv.apply_symm_apply]; exact i.property)⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def table (φ : Equiv.Perm A) (hn : Odd n) : Equiv.Perm (Table n A) :=
  Equiv.arrowCongr (g.index hn) φ

theorem table_apply (φ : Equiv.Perm A) (hn : Odd n) (x : Table n A) (i : Index n) :
    g.table φ hn x (g.index hn i) = φ (x i) := by
  change φ (x ((g.index hn).symm (g.index hn i))) = _
  rw [Equiv.symm_apply_apply]

theorem reading (φ : Equiv.Perm A) (hn : Odd n) (x : Table n A) {H : A → ℝ}
    (hH : ∀ b, H (φ b) = H b) (t : ℝ) :
    tableField n t H (g.table φ hn x) = g.rigid.sample (tableField n t H x) := by
  ext f
  rw [Rigid.sample_apply,tableField_apply,tableField_apply,U,U]
  refine congrArg (t * ·) (congrArg (((n:ℝ)^3)⁻¹ * ·) ?_)
  symm
  refine Fintype.sum_equiv (g.index hn) _ _ fun i => ?_
  rw [table_apply,hH,Response.Block.weight,Response.Block.weight,Rigid.pull_apply]
  exact congrArg (fun z => f z * H (x i)) (g.point (n:ℝ)⁻¹ i.val)

theorem fine_sample (hn : 0 < n) (Δ : ℝ) (X : TemperedField) :
    fine n hn Δ (g.rigid.sample X) = g.rigid.sample (fine n hn Δ X) := by
  ext f
  change (n:ℝ)^(3-Δ) * X (g.rigid.pull (dilateTest n (Nat.cast_pos.mpr hn) f)) =
    (n:ℝ)^(3-Δ) * X (dilateTest n (Nat.cast_pos.mpr hn) (g.rigid.pull f))
  refine congrArg (_ * ·) (congrArg X (SchwartzMap.ext fun x => ?_))
  rw [Rigid.pull_apply]
  change f ((n:ℝ) • g.rigid.motion x) = g.rigid.pull f ((n:ℝ) • x)
  rw [Rigid.pull_apply,g.map_smul]

theorem shift_sample (j : Site) (X : TemperedField) :
    Coupling.shift (latticePoint 1 (g.site j)) (g.rigid.sample X) =
      g.rigid.sample (Coupling.shift (latticePoint 1 j) X) := by
  ext f
  rw [shift_apply,Rigid.sample_apply,Rigid.sample_apply,shift_apply]
  refine congrArg X (SchwartzMap.ext fun x => ?_)
  rw [Rigid.pull_apply,SchwartzMap.compSubConstCLM_apply,SchwartzMap.compSubConstCLM_apply,
    Rigid.pull_apply,g.map_sub,g.point]

end Motion

structure Symmetric (P : Protocol ν p) (g : Motion) (φ : Equiv.Perm P.menu.A) : Prop where
  mark : ∀ b, P.menu.mark (φ b) = P.menu.mark b
  sensor : ∀ i X b, (((P.menu.rule i).sensor.read (g.rigid.sample X)).mass (φ b)) =
    (((P.menu.rule i).sensor.read X).mass b)

end UniqueCFT.Report.Spatial
end

module

public import UniqueCFT.Lattice.Mirror.Agreement
public import UniqueCFT.Lattice.Mirror.Region
public import UniqueCFT.Lattice.Wiring.Bound
public import UniqueCFT.Lattice.Wiring.Connection
public import NonGaussianQFT.Energy.Covariance

/-! Wired comparison of agreement crossings in a free lattice box.
The original terminals are the full reflection orbits of the patches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Grid Wiring Mixing IsingI.BoxHit

theorem agree_le_full (M : FoldedGraph V E) (hm : Splits M) {U W : Finset V}
    (hu : U ⊆ M.front) (hw : W ⊆ M.front) :
    agree M U W ≤ wiredCorrelation (IsingI.Harnack.coupling M.full)
      (reflectBoth M U) (reflectBoth M W) := by
  rw [← couplingOn_univ, ← fkWiredConnection_eq]
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [agree, sectorAvg, agreeAt, fkConnection, fkConnects, reflectBoth, fkWiredConnection]
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [agree, sectorAvg, agreeAt, fkConnection, fkConnects, reflectBoth, fkWiredConnection]
  exact agree_le_wired M hm hu hw hU hW

theorem mirror_radius (i : Fin 3) (x : Site) :
    latticeRadius (reflectSite i x) = latticeRadius x := by
  have he (r : ℕ) : latticeRadius (reflectSite i x) ≤ r ↔ latticeRadius x ≤ r := by
    rw [← mem_box_iff_latticeRadius_le, ← mem_box_iff_latticeRadius_le,
      reflectSite_mem_box_iff]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

variable {N r : ℕ} {i : Fin 3} {x : Site} {v : ↥(box N)}

theorem frontShell_subset (N : ℕ) (i : Fin 3) (r : ℕ) :
    frontShell N i r ⊆ (foldedBox N i).front :=
  fun _ hx => foldedBox_mem_front.mpr (mem_frontShell.mp hx).2

theorem reflectBoth_frontShell :
    v ∈ reflectBoth (foldedBox N i) (frontShell N i r) ↔ latticeRadius v.val = r := by
  rw [mem_reflectBoth, mem_frontShell, mem_frontShell, foldedBox_flip_val, mirror_radius]
  simp only [reflectSite_apply, Function.update_self]
  omega

theorem reflectBoth_patch :
    v ∈ reflectBoth (foldedBox N i) (patch N x r) ↔
      latticeRadius (v.val - x) ≤ r ∨ latticeRadius (v.val - reflectSite i x) ≤ r := by
  rw [mem_reflectBoth, mem_patch, mem_patch, foldedBox_flip_val,
    ← mirror_radius i (v.val - reflectSite i x), Lattice.reflectSite_sub, Lattice.reflectSite_invol]

/-- The agreement part of the crossing cost between two concentric
boundaries, uniform in the free ambient box. -/
theorem exists_agree_shell (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (r R : ℕ), 0 < r → b * r ≤ R → ∀ (i : Fin 3) (N : ℕ),
        agree (foldedBox N i) (frontShell N i r) (frontShell N i R) ≤
          C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_wired_exterior ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro r R hr hR i N
  refine (agree_le_full (foldedBox N i) (splits_foldedBox N i)
    (frontShell_subset N i r) (frontShell_subset N i R)).trans ?_
  rw [foldedBox_full]
  refine h _ 0 r R hr hR _ _ ?_ ?_
  · intro v hv
    rw [sub_zero, reflectBoth_frontShell.mp hv]
  · intro v hv
    rw [sub_zero, reflectBoth_frontShell.mp hv]

end UniqueCFT.Mirror
end

module

public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Spatial.Update
public import UniqueCFT.Lattice.Report.Stationary
public import UniqueCFT.Lattice.Report.Orbit

/-! Symmetry of each microscopic cell in an actual finite orbit.
Translation propagates the statement at the origin to all indices,
and a centered odd block preserves it at any scalar gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {G : Type} [Group G] [Fintype G] {D : Action G} (q : MenuAction D P.menu)
    {s n : ℕ} {hn : 0 < n} {t : ℝ}

def Cell (g : G) (W : Allowed P s) : Prop :=
  ∀ (σ : SpinConfiguration) b, ((W.copies 0).kernel σ).mass (q.act g b) =
    ((W.copies 0).kernel (fun i => σ ((D.motion g).site i))).mass b

theorem initial_cell {i : P.menu.I} (hi : P.applicable s i) (g : G) :
    q.Cell g (Allowed.initial hi) := by
  have h₀ (σ : SpinConfiguration) :
      ((Allowed.initial hi).copies 0).kernel σ =
        (P.menu.rule i).sensor.read (normalizedMagnetization ν p (s:ℝ)⁻¹ σ) := by
    simp only [Allowed.copies,Instrument.copies,Instrument.move,smul_zero,add_zero]
    exact (P.menu.rule i).sensor.rule_eq ν p hi.2.2.1.1 σ
  intro σ b
  rw [h₀,h₀,D.field ν p g (inv_pos.mpr (Nat.cast_pos.mpr hi.1))]
  have hh := q.sensor g i
    ((D.motion g⁻¹).rigid.sample (normalizedMagnetization ν p (s:ℝ)⁻¹ σ)) b
  rwa [← D.sample_mul,mul_inv_cancel,D.sample_one] at hh

variable {q} {g : G} {W : Allowed P s} {Y : Allowed P (s*n)}

theorem Cell.at_site (h : q.Cell g W) (σ : SpinConfiguration) (i : Site) (b : P.menu.A) :
    ((W.copies ((D.motion g).site i)).kernel σ).mass (q.act g b) =
      ((W.copies i).kernel (fun j => σ ((D.motion g).site j))).mass b := by
  have hl := W.shift_copies 0 ((D.motion g).site i) σ
  have hr := W.shift_copies 0 i (fun j => σ ((D.motion g).site j))
  have hm : (D.motion g).site (s • i) = s • (D.motion g).site i :=
    (D.relabel q.act g).site_nsmul s i
  rw [zero_add] at hl hr
  rw [hl,hr,h]
  simp only [(D.motion g).site_add,hm]

theorem Cell.table (h : q.Cell g W) (ho : Odd n)
    (σ : SpinConfiguration) (x : Table n P.menu.A) :
    ((entries W.copies n).kernel σ).mass ((D.motion g).table (q.act g) ho x) =
      ((entries W.copies n).kernel (fun j => σ ((D.motion g).site j))).mass x := by
  symm
  refine Fintype.prod_equiv ((D.motion g).index ho) _ _ fun i => ?_
  rw [Motion.table_apply]
  exact (h.at_site σ i.val (x i)).symm

theorem Cell.next (h : q.Cell g W) (ho : Odd n) (hy : W.Follows Y hn t) : q.Cell g Y := by
  intro σ b
  rw [Restart.follows_kernel hy,Restart.follows_kernel hy,Formula.effective,Formula.effective,
    Law.bind_mass,Law.bind_mass,Law.mean,Law.mean]
  symm
  refine Fintype.sum_equiv ((D.motion g).table (q.act g) ho) _ _ fun x => ?_
  rw [h.table,(q.symmetric g).block]

variable (q)

theorem orbit_cell (O : Orbit P s n) (ho : Odd n)
    (hi : ∃ i h, O.state 0 = Allowed.initial (i := i) h) (j : ℕ) (g : G) :
    q.Cell g (O.state j) := by
  induction j with
  | zero =>
    obtain ⟨i,h,he⟩ := hi
    rw [he]
    exact q.initial_cell h g
  | succ j ih => exact ih.next ho (O.follows j)

end UniqueCFT.Report.Spatial.MenuAction
end

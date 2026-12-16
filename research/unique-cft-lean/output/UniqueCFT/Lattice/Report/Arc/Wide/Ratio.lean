module

public import UniqueCFT.Lattice.Report.Arc.Wide.Visible
public import UniqueCFT.Lattice.Report.Arc.RatioSpin

/-! A scalar limit of all finite-volume derivative readings gives
an exact density representation. In particular, arbitrary cofinal
subsequences and ultrafilters lead to the same marking. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Filter
open Radial (Weight Space Step)
open scoped Classical TensorProduct Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} (B : Base A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) (h : Space P.menu.A)

def insertion :=
  scoreInsertion (reportDerivative B D q h)
    (Posterior.reverse w a q (report B D q)) 0 (unit A P.menu.A)

def pushed :=
  transported n (Posterior.reverse w a q (report B D q)) (1 ⊗ₜ[ℝ] root w a h)
    (insertion B D q h)

theorem full_limit (hu : Resampling.realPart B q ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (x : Site → P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Converges (column a x l (pushed B D q h))
      (fun j => l (taylor B q (fun u => fderiv ℝ (D.trial j x) u h))) := by
  simp_rw [taylor_direction]
  exact direction_limit D hu (report_matches B D q) hc ho x (fun _ => a)
    (1 ⊗ₜ[ℝ] root w a h) (reportDerivative B D q h) l

theorem ratio_of_limit (hu : Resampling.realPart B q ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    {U : Filter ℕ} [U.NeBot] {g : ℕ → ℕ} (hg : Tendsto g U atTop)
    {u : A ⊗[ℝ] Space P.menu.A}
    (hl : ∀ (l : A →ₗ[ℝ] ℝ) (x : Site → P.menu.A),
      Tendsto (fun j => l (taylor B q (fun z => fderiv ℝ (D.trial (g j) x) z h))) U
        (𝓝 (Radial.read w x (coefficient l u)))) :
    Ratio w a (pushed B D q h) u := by
  intro l x
  obtain ⟨c,hh,ht⟩ := full_limit B D q h hu hc ho x l
  rw [← tendsto_nhds_unique (ht.comp hg) (hl l x)]
  exact hh

variable {H : Type} [AddCommGroup H] [Module A H]
    {L : Local A P.menu.A →ₗ[A] H} {C : Module.End A H}

theorem marked_push (hu : Resampling.realPart B q ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hw : Posterior.WordLaw w a q q (report B D q))
    (ht : ∀ i V, L (shiftA A P.menu.A i V) = L V)
    (hr : ∀ V, L (Posterior.reverse w a q (report B D q) V) = C (L V))
    (hl : ∀ m V, L (Resampling.project B w a q m V) = L V) :
    L (pushed B D q h) = (n:A)^3 • C (L (1 ⊗ₜ[ℝ] root w a h)) := by
  apply read_transported ht hr
  exact read_scoreInsertion (Posterior.solved_report D hu hc.compatible ho)
    hw (reportDerivative_zero B D q h) L hl 0 (unit A P.menu.A)

end UniqueCFT.Report.Arc.Wide
end

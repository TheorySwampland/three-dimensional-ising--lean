module

public import StressTensor.IsingIII.DoubleCone.Prefix.Gap
import Mathlib.Data.List.OfFn

/-! Magnetic bra detection on an entire vertical ray, including the
first heat interval and all choices of intermediate cuts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open RealTime.Chain (Between)
open RealTime.Detection.Single (exists_zero_cut reverse_inner)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot join join_zero foot_join)
open RealTime.Kernel (delay Gaps)

variable {b : Fin (l+1) → ℝ} {d s t : Fin n → ℝ}

open RealTime (evolution)
open RealTime.Word (orbitOp orbitVector)
open OPE.Buffered.Magnetic (vector_eq_chain)

variable (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)

def atom (v : Fin k ⊕ Fin m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (q : Point 2) :
    RealTime.Kernel.Op R :=
  orbitOp (fun y => RealTime.Kernel.slot D M i j v y hs ht) q

private theorem atom_magnetic {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (q : Point 2) (a : Fin m)
    {b : Fin k ⊕ Fin m} (hb : b = Sum.inr a) (x : Point 2)
    (hx : x = join 0 (foot q)) (he : s = u) (hf : t = v) :
    atom D M i j b hs ht x = RealTime.Chain.magnetic hσ ha M (foot q) hu hv := by
  subst s t b x
  rw [atom, orbitOp, join_zero, foot_join, neg_zero, (evolution R).zero, one_mul, mul_one]
  rfl

private theorem atom_extend {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (b : Fin k ⊕ Fin (l+m)) (a : Fin k ⊕ Fin m)
    (hb : b = Sum.map id (Fin.natAdd l) a) (x y : Point 2) (hx : x = y)
    (he : s = u) (hf : t = v) :
    atom D M i j b hs ht x = atom D M i j a hu hv y := by
  subst s t b x
  cases a <;> rfl

set_option maxHeartbeats 500000 in
theorem product (hY : Ordered Y) (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u)
    (h₀ : ∀ u : Fin n, u.val = 0 → s u = d u)
    (hg : ∀ u : Fin n, ∀ hu : u.val+1 < n, t u + s ⟨u.val+1,hu⟩ = d ⟨u.val+1,hu⟩ - d u)
    (X : Config 2 n) :
    reading D M i j e Y (RealTime.Word.lift X d) =
      ⟪vector hσ Y, orbitVector M D i j e hs ht X⟫_ℂ := by
  obtain ⟨b,hb,hb₀⟩ := exists_zero_cut Y hY.2 hY.1
  let F := fun u : Fin l => RealTime.Chain.magnetic hσ ha M (foot (Y u))
    (sub_pos.mpr (hb u).1) (sub_pos.mpr (hb u).2)
  let B := fun u : Fin l => (F u.rev).adjoint
  let A := fun u : Fin n => atom D M i j (e u) (hs u) (ht u) (X u)
  have hl : ∀ u, 0 < before Y b u := fun u => sub_pos.mpr (hb u.rev).2
  have hr : ∀ u, 0 < after Y b u := fun u => sub_pos.mpr (hb u.rev).1
  let P := fun u : Fin (l+n) => atom D M i j (extend l e u)
    (append_positive hl hs u) (append_positive hr ht u) (Fin.append (leftPos Y) X u)
  have hp : P = Fin.append B A := by
    funext u
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u
    · rw [Fin.append_left]
      dsimp only [B, F]
      rw [RealTime.Chain.magnetic_adjoint]
      exact atom_magnetic D M i j _ _ _ _ (Y u.rev) (u.castAdd m)
        (extend_left e u) _ (Fin.append_left ..) (Fin.append_left ..) (Fin.append_left ..)
    · rw [Fin.append_right]
      exact atom_extend D M i j _ _ _ _ _ (e u) (extend_right e u l) _ _
        (Fin.append_right ..) (Fin.append_right ..) (Fin.append_right ..)
  rw [reading, RealTime.Kernel.mixed_real D M i j (extend l e) _ (append_positive hl hs)
    (append_positive hr ht) (gaps_lift Y hb₀ h₀ hg X), vector_eq_chain hσ ha M Y b hb hb₀]
  change ⟪GNS.vacuum R, (List.ofFn P).prod (GNS.vacuum R)⟫_ℂ =
    ⟪(List.ofFn F).prod (GNS.vacuum R), (List.ofFn A).prod (GNS.vacuum R)⟫_ℂ
  rw [hp, List.ofFn_fin_append, List.prod_append]
  exact (reverse_inner F B (fun _ => rfl) _ _).symm

open scoped SchwartzMap in
theorem ray (hY : Ordered Y) (f : Fin n → 𝓢(Point 2, ℂ)) :
    Delay.RayLimit (RealTime.Word.weight f) (reading D M i j e Y)
      ⟪vector hσ Y,
        RealTime.Word.product (fun u => RealTime.Pinch.matrix M D i j (e u)) f⟫_ℂ := by
  intro c hc hm
  apply RealTime.Word.mixed_bra_ray M D i j e f (vector hσ Y) c
    (F := fun ε X => reading D M i j e Y (Delay.verticalPoints c ε X))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  obtain ⟨s,t,hs,ht,h₀,hg⟩ := ray_cuts (d := fun u => ε * c u)
    (fun u => mul_pos hp (hc u)) (fun _ _ hij => mul_lt_mul_of_pos_left (hm hij) hp)
  exact ⟨s,t,hs,ht,h₀,hg,product D M i j e hY hs ht h₀ hg⟩

#check @atom
#print axioms atom
#check @product
#print axioms product
#check @ray
#print axioms ray

end StressTensor.IsingIII.DoubleCone.Prefix
end

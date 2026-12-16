module

public import UniqueCFT.Field.GNS.Wightman
public import UniqueCFT.Entropy.Planar.CompressionPair
public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! The magnetic local algebra on the actual Wightman Hilbert space.
The graph uses every real Schwartz word in the input domain. Its closed
span is invariant under all bounded operators in the local commutant,
by the two-vector bicommutant theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Entropy.PulseWord.Algebra Entropy.Planar
open scoped InnerProductSpace

variable (R : WightmanFamily 2) {O V : Set (Point 2)} {f : RealTest}

/-- Test localization is in physical spacetime coordinates. -/
def Supported (O : Set (Point 2)) (f : RealTest) : Prop :=
  HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ O

theorem Supported.mono (hf : Supported O f) (ho : O ⊆ V) : Supported V f :=
  ⟨hf.1,hf.2.trans ho⟩

def letterPair (f : RealTest) (u : List RealTest) : Double.Space (GNS.space R) :=
  Double.pair (vector R u) (vector R (f :: u))

def graph (f : RealTest) : Submodule ℂ (Double.Space (GNS.space R)) :=
  (Submodule.span ℂ (Set.range (letterPair R f))).topologicalClosure

theorem graph_closed (f : RealTest) :
    IsClosed (graph R f : Set (Double.Space (GNS.space R))) :=
  Submodule.isClosed_topologicalClosure _

theorem letter_mem (f : RealTest) (u : List RealTest) : letterPair R f u ∈ graph R f :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨u,rfl⟩)

theorem graph_induction {P : Double.Space (GNS.space R) → Prop}
    (hc : IsClosed {y | P y}) (hp : ∀ u, P (letterPair R f u))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ z : ℂ, ∀ x, P x → P (z • x))
    {v : Double.Space (GNS.space R)} (hv : v ∈ graph R f) : P v := by
  refine hc.closure_subset_iff.mpr ?_ hv
  intro y hy
  change P y
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨u,rfl⟩ := hy; exact hp u
  | zero => exact hz
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul z x _ hx => exact hs z x hx

theorem graph_pairing {v : Double.Space (GNS.space R)} (hv : v ∈ graph R f)
    (u : List RealTest) :
    ⟪v.fst,vector R (f :: u)⟫_ℂ = ⟪v.snd,vector R u⟫_ℂ := by
  refine graph_induction R (P := fun z =>
    ⟪z.fst,vector R (f :: u)⟫_ℂ = ⟪z.snd,vector R u⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun w => ?_) ?_ ?_ ?_ hv
  · change ⟪vector R w,vector R (f :: u)⟫_ℂ = ⟪vector R (f :: w),vector R u⟫_ℂ
    rw [inner_vector, inner_vector, List.reverse_cons, List.append_assoc, List.singleton_append]
  · simp
  · intro x y hx hy
    simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left, hx, hy]
  · intro c x hx
    simp only [WithLp.smul_fst, WithLp.smul_snd, inner_smul_left, hx]

/-- Bounded self-adjoint operators preserving each closed field graph. -/
def guards (O : Set (Point 2)) : Operators (GNS.space R) :=
  {B | IsSelfAdjoint B ∧ ∀ f, Supported O f → ∀ z ∈ graph R f, Double.diag B z ∈ graph R f}

def localAlg (O : Set (Point 2)) : VonNeumannAlgebra (GNS.space R) := dual (guards R O)

theorem mem_localAlg {B : GNS.space R →L[ℂ] GNS.space R} :
    B ∈ localAlg R O ↔ ∀ A ∈ guards R O, A * B = B * A :=
  mem_dual_selfAdjoint (fun _ h => h.1)

theorem localAlg_mono (ho : O ⊆ V) : localAlg R O ≤ localAlg R V := by
  intro B hB
  rw [mem_localAlg] at hB ⊢
  exact fun A hA => hB A ⟨hA.1,fun _ hf => hA.2 _ (hf.mono ho)⟩

theorem guard_mem {B : GNS.space R →L[ℂ] GNS.space R} (hB : B ∈ guards R O) :
    B ∈ (localAlg R O).commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ h => ((mem_localAlg R).mp h B hB).symm

theorem graph_preserved {B : GNS.space R →L[ℂ] GNS.space R}
    (hB : B ∈ (localAlg R O).commutant) (hf : Supported O f) :
    ∀ z ∈ graph R f, Double.diag B z ∈ graph R f :=
  preserve_relation (X := guards R O) (fun _ h => h.1) (graph_closed R _)
    (fun _ h => h.2 _ hf) hB

theorem move_letter {B : GNS.space R →L[ℂ] GNS.space R}
    (hB : B ∈ (localAlg R O).commutant) (hf : Supported O f) (u v : List RealTest) :
    ⟪B (vector R v),vector R (f :: u)⟫_ℂ = ⟪B (vector R (f :: v)),vector R u⟫_ℂ :=
  graph_pairing R (graph_preserved R hB hf _ (letter_mem R f v)) u

theorem move_word {B : GNS.space R →L[ℂ] GNS.space R}
    (hB : B ∈ (localAlg R O).commutant) {u : List RealTest}
    (hu : ∀ f ∈ u, Supported O f) (v : List RealTest) :
    ⟪B (vector R v),vector R u⟫_ℂ = ⟪B (vector R (u.reverse ++ v)),GNS.vacuum R⟫_ℂ := by
  induction u generalizing v with
  | nil => rfl
  | cons f u ih =>
    rw [move_letter R hB (hu f List.mem_cons_self) u v,
      ih (fun g hg => hu g (List.mem_cons_of_mem f hg)) (f :: v),
      List.reverse_cons, List.append_assoc, List.singleton_append]

end UniqueCFT.GNS.Spectrum.Edge
end

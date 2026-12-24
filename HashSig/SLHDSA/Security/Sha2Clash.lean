/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.Sha2Roles
public import HashSig.SLHDSA.Security.RunProvenance

/-!
# No clash of the SHA-2 roles at a public seed that is not weak

`sha2StrongAdvantage_pure_le` bounds the strong advantage at a fixed public seed by the
probability that the run over the roles wins strongly or ends with a clash: two distinct cached
roles with the same SHA-2 string. This module shows that at a public seed that is not weak
(`IsWeakSha2Seed`) the run has no clash on its support.

Every cached role is a role of an honest algorithm or a role the routed forger queries. The
forger's roles are read back from their strings by the router
(`allQueriesSatisfy_route_tableRouter`).
The honest algorithms query the tweakable hash at the public seed and honest address keys, `H_msg`
at the public seed, and `PRF_msg`; over the roles these are `thash` roles at the seed and honest
keys, `hmsg` roles at the seed, and HMAC roles (`Sha2HonestRole`), all read back at a seed that is
not weak (`sha2Classify_encode_of_sha2HonestRole`). Two roles read back from one string are equal.

## Main statements

* `Sha2HonestRole`: the roles of the honest algorithms at a public seed.
* `not_clash_of_mem_support_sha2RoleRun`: no clash on the support of the run over the roles.
* `sha2StrongAdvantage_pure_le_of_not_weak`: the strong advantage at a seed that is not weak is at
  most the probability that the run over the roles wins strongly.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace SLHDSA.Security

open Concrete

variable {vp : ValidatedParams}

variable (vp) in
/-- The roles the honest algorithms query at the public seed `pkSeed`: `thash` roles at the seed
and an honest address key, `hmsg` roles at the seed, and the HMAC roles. -/
@[expose] def Sha2HonestRole (pkSeed : Bytes vp.params.n) : Sha2Role vp → Prop
  | .thash s k _ => s = pkSeed ∧ IsHonestKey vp (sha2Core vp) k
  | .hmsg _ s _ => s = pkSeed
  | .inner .. => True
  | .outer .. => True
  | .other _ => False

/-- **The honest roles are read back** from their strings at a public seed that is not weak. -/
theorem sha2Classify_encode_of_sha2HonestRole (hn : vp.params.n ≤ 32)
    {pkSeed : (sha2Core vp).PkSeed} (hw : ¬IsWeakSha2Seed pkSeed) {j : Sha2Role vp}
    (h : Sha2HonestRole vp pkSeed j) : sha2Classify vp pkSeed (j.encode vp) = j := by
  rcases j with ⟨s, k, xs⟩ | ⟨r, s, rest⟩ | ⟨k, o, msg⟩ | ⟨k, e⟩ | x
  · obtain ⟨rfl, hk⟩ := h
    exact sha2Classify_encode_thash hn vp.valid.n_pos hk xs
  · obtain rfl := h
    exact sha2Classify_encode_hmsg hn hw r rest
  · exact sha2Classify_encode_inner hn vp.valid.n_pos hw k o msg
  · exact sha2Classify_encode_outer hn vp.valid.n_pos hw k e
  · exact h.elim

/-- A list of programs, each of whose queries satisfies `P`, run in turn makes only queries
satisfying `P`. -/
theorem allQueriesSatisfy_list_mapM {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} {f : α → OracleComp spec β} :
    ∀ {l : List α}, (∀ a ∈ l, AllQueriesSatisfy (f a) P) → AllQueriesSatisfy (l.mapM f) P
  | [], _ => allQueriesSatisfy_pure _ _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h a List.mem_cons_self) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_list_mapM fun b hb => h b
        (List.mem_cons_of_mem a hb)) fun _ => allQueriesSatisfy_pure _ _

/-- A typed query of an honest algorithm at the public seed `pkSeed`, evaluated over the roles,
queries honest roles only. -/
theorem allQueriesSatisfy_sha2RoleImpl {pk : PublicKeyCore (sha2Core vp)}
    {skPrf : (sha2Core vp).SkPrf} (t : (unifSpec + hashSpec (sha2Core vp)).Domain)
    (ht : Sum.elim (fun _ => True) (IsHonestQuery vp pk skPrf) t) :
    AllQueriesSatisfy (sha2RoleImpl vp t)
      (Sum.elim (fun _ => True) (Sha2HonestRole vp pk.pkSeed)) := by
  rcases t with n | ((⟨s, k, xs⟩ | ⟨r, s, root, msg⟩) | q)
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact (allQueriesSatisfy_query_iff _ _).2 ht
  · obtain ⟨rfl, -⟩ := ht
    refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl) fun d => ?_
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact allQueriesSatisfy_list_mapM fun c _ => (allQueriesSatisfy_query_iff _ _).2 rfl
  · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) fun _ =>
      (allQueriesSatisfy_query_iff _ _).2 trivial

/-- A program of typed queries honest for `pk` and `skPrf`, evaluated over the roles, queries
honest roles at the public seed of `pk` only. -/
theorem allQueriesSatisfy_simulateQ_sha2RoleImpl {α : Type} {pk : PublicKeyCore (sha2Core vp)}
    {skPrf : (sha2Core vp).SkPrf} {oa : OracleComp (unifSpec + hashSpec (sha2Core vp)) α}
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (IsHonestQuery vp pk skPrf))) :
    AllQueriesSatisfy (simulateQ (sha2RoleImpl vp) oa)
      (Sum.elim (fun _ => True) (Sha2HonestRole vp pk.pkSeed)) :=
  h.simulateQ fun t ht => allQueriesSatisfy_sha2RoleImpl t ht

/-! ## The run over the roles -/

section Run

variable {optRand : PublicKeyCore (sha2Core vp) → ProbComp (sha2Core vp).Y}

/-- Key generation at a fixed public seed draws the key pair at that seed. -/
theorem romScheme_keygen_pure (pkSeed : (sha2Core vp).PkSeed) :
    (romScheme (sha2Core vp) (Equiv.refl _) optRand (pure pkSeed)).keygen =
      romKeygenAt (sha2Core vp) (Equiv.refl _) pkSeed := by
  refine (romScheme_keygen (core := sha2Core vp) _ optRand _).trans ?_
  simp [romKeygenAt]

/-- A key pair drawn at the public seed `pkSeed` is at that seed, and its secret key carries the
public key's seed and root. -/
theorem pkSeed_eq_of_mem_support_romKeygenAt {pkSeed : (sha2Core vp).PkSeed}
    {z : PublicKeyCore (sha2Core vp) × SecretKeyCore (sha2Core vp)}
    (hz : z ∈ support (romKeygenAt (sha2Core vp) (Equiv.refl _) pkSeed)) :
    z.1.pkSeed = pkSeed ∧ z.2.pkSeed = z.1.pkSeed ∧ z.2.pkRoot = z.1.pkRoot := by
  simp only [romKeygenAt, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hz
  exact ⟨rfl, rfl, rfl⟩

/-- Key generation at the public seed `pkSeed`, over the roles, queries honest roles at that seed
only. -/
theorem allQueriesSatisfy_sha2RoleScheme_keygen (pkSeed : (sha2Core vp).PkSeed) :
    AllQueriesSatisfy (sha2RoleScheme vp optRand (pure pkSeed)).keygen
      (Sum.elim (fun _ => True) (Sha2HonestRole vp pkSeed)) := by
  change AllQueriesSatisfy (simulateQ (sha2RoleImpl vp)
    (romScheme (sha2Core vp) (Equiv.refl _) optRand (pure pkSeed)).keygen) _
  rw [romScheme_keygen_pure]
  refine allQueriesSatisfy_simulateQ_sha2RoleImpl (pk := ⟨pkSeed, pkSeed⟩)
    (skPrf := pkSeed) ?_
  refine allQueriesSatisfy_bind (allQueriesSatisfy_liftM_sum_elim _ _) fun skSeed =>
    allQueriesSatisfy_bind (allQueriesSatisfy_liftM_sum_elim _ _) fun _ =>
      allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  exact allQueriesSatisfy_keygenInternalWithSecretM_oracleSecret (sha2Core vp) (Equiv.refl _)
    pkSeed skSeed rfl pkSeed

/-- **Provenance of the cached roles.** At a fixed public seed, every role in the final cache of
the run over the roles against the routed adversary is an honest role at the seed or is read back
from its string by the router at the seed. -/
theorem sha2HonestRole_or_of_mem_support_sha2RoleRun (hn : vp.params.n ≤ 32)
    (pkSeed : (sha2Core vp).PkSeed)
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed)))
    {z : UnforgeableTranscript (List Byte) (PublicKeyCore (sha2Core vp))
      (SecretKeyCore (sha2Core vp)) (GeneralScheme.SignatureCore vp (sha2Core vp)) ×
      (sha2RoleSpec vp).QueryCache}
    (hz : z ∈ support ((simulateQ (sha2RoleSpec vp).romImpl
      (unforgeableTranscriptExperiment (sha2RouteAdv vp hn adv))).run ∅)) :
    ∀ j, (z.2 j).isSome →
      Sha2HonestRole vp pkSeed j ∨ sha2Classify vp pkSeed (j.encode vp) = j := by
  -- Thread the predicate through key generation, the forger with its signing oracle, and
  -- verification.
  obtain ⟨s₁, s₂, hk, hf, hv⟩ :=
    exists_mem_support_run_of_mem_support_run_unforgeableTranscriptExperiment
      (sha2RoleSpec vp).romImpl _ hz
  have hk' : (z.1.pk, z.1.sk) ∈ support (romKeygenAt (sha2Core vp) (Equiv.refl _) pkSeed) := by
    rw [← romScheme_keygen_pure (optRand := optRand)]
    refine support_simulateQ_subset (sha2RoleImpl vp) _ ?_
    refine support_simulateQ_run'_subset (sha2RoleSpec vp).romImpl _ ∅ ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨_, hk, rfl⟩
  obtain ⟨hpk, hs, hr⟩ := pkSeed_eq_of_mem_support_romKeygenAt hk'
  let P : Sha2Role vp → Prop := fun j =>
    Sha2HonestRole vp pkSeed j ∨ sha2Classify vp pkSeed (j.encode vp) = j
  have hP : ∀ {Q : Sha2Role vp → Prop}, (∀ j, Q j → P j) →
      ∀ t : ℕ ⊕ Sha2Role vp,
        Sum.elim (fun _ => True) Q t → Sum.elim (fun _ => True) P t := fun hQ t ht => by
    rcases t with n | t
    exacts [trivial, hQ t ht]
  have hk₁ : ∀ j, (s₁ j).isSome → P j := forall_isSome_of_mem_support_run_simulateQ_romImpl
    ((allQueriesSatisfy_sha2RoleScheme_keygen pkSeed).mono (hP fun _ => Or.inl))
    (fun _ h => by simp at h) hk
  have hadv := RandomOracleEncoding.allQueriesSatisfy_route_tableRouter
    (sigAlg := sha2RoleScheme vp optRand (pure pkSeed))
    (Ek := fun pk : PublicKeyCore (sha2Core vp) => sha2Encoding vp hn pk.pkSeed)
    adv ∅ z.1.pk
  have hf' := holds_of_mem_support_run_runWithSigningOracle (sha2RoleSpec vp).romImpl _ z.1.pk
    z.1.sk (allowed := Sum.elim (fun _ => True) fun t =>
      (sha2Encoding vp hn z.1.pk.pkSeed).route ((sha2Encoding vp hn z.1.pk.pkSeed).encode t) =
        some t)
    (fun _ c => ∀ j, (c j).isSome → P j)
    (fun t ht _ _ hc _ hz => forall_isSome_of_mem_support_run_romImpl
      (hP (fun j hj => Or.inr ?_) t ht) hc hz)
    (fun msg _ _ hc _ hz => forall_isSome_of_mem_support_run_simulateQ_romImpl
      ((allQueriesSatisfy_simulateQ_sha2RoleImpl
        (allQueriesSatisfy_romScheme_sign (Equiv.refl _) optRand (pure pkSeed) hs hr msg)).mono
        (hP fun j hj => Or.inl (hpk ▸ hj))) hc hz)
    hadv hk₁ hf
  · exact forall_isSome_of_mem_support_run_simulateQ_romImpl
      ((allQueriesSatisfy_simulateQ_sha2RoleImpl
        (allQueriesSatisfy_verifyInternalM_isHonestQuery z.1.msg z.1.sig z.1.pk
          z.1.sk.skPrf)).mono (hP fun j hj => Or.inl (hpk ▸ hj))) hf' hv
  · rw [← hpk]
    exact Option.some.inj hj

/-- **No clash at a seed that is not weak.** On the support of the run over the roles against the
routed adversary at a public seed that is not weak, no two distinct cached roles have the same
SHA-2 string. -/
theorem not_clash_of_mem_support_sha2RoleRun (hn : vp.params.n ≤ 32)
    {pkSeed : (sha2Core vp).PkSeed} (hw : ¬IsWeakSha2Seed pkSeed)
    (adv : UnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed)))
    {z : UnforgeableTranscript (List Byte) (PublicKeyCore (sha2Core vp))
      (SecretKeyCore (sha2Core vp)) (GeneralScheme.SignatureCore vp (sha2Core vp)) ×
      (sha2RoleSpec vp).QueryCache}
    (hz : z ∈ support ((simulateQ (sha2RoleSpec vp).romImpl
      (unforgeableTranscriptExperiment (sha2RouteAdv vp hn adv))).run ∅)) :
    ¬(sha2Encoding vp hn pkSeed).Clash z.2 := by
  rintro ⟨q, q', hne, hq, hq', heq⟩
  have hfix : ∀ j, (z.2 j).isSome → sha2Classify vp pkSeed (j.encode vp) = j := fun j hj =>
    (sha2HonestRole_or_of_mem_support_sha2RoleRun hn pkSeed adv hz j hj).elim
      (sha2Classify_encode_of_sha2HonestRole hn hw) id
  have heq' : q.encode vp = q'.encode vp := heq
  exact hne ((hfix q hq).symm.trans (heq' ▸ hfix q' hq'))

end Run

/-- **SLH-DSA over the SHA-2 oracle at a seed that is not weak.** At a fixed public seed that is
not weak, the strong forging advantage of an adversary against `sha2RomScheme` is at most the
probability that the run of `sha2RoleScheme` against the routed adversary in the random oracle
model of the roles wins strongly. -/
theorem sha2StrongAdvantage_pure_le_of_not_weak {optRand : PublicKeyCore (sha2Core vp) →
      ProbComp (sha2Core vp).Y} (hn : vp.params.n ≤ 32) {pkSeed : (sha2Core vp).PkSeed}
    (hw : ¬IsWeakSha2Seed pkSeed)
    (adv : StrongUnforgeableAdversary (sha2RomScheme vp optRand (pure pkSeed))) :
    sha2StrongAdvantage vp adv ≤
      Pr{let z ← (simulateQ (sha2RoleSpec vp).romImpl (unforgeableTranscriptExperiment
          (sha2RouteAdv vp hn adv.toUnforgeableAdversary))).run ∅}[z.1.strongWins = true] :=
  (sha2StrongAdvantage_pure_le hn pkSeed adv).trans <| prEvent_mono_of_support _ _ _
    fun _ hz h => h.resolve_right (not_clash_of_mem_support_sha2RoleRun hn hw _ hz)

end SLHDSA.Security

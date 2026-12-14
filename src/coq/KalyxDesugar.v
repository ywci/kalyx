(*! Kalyx | Desugaring: Koika.TypedSyntax.action -> KalyxSource !*)
From Coq Require Import Strings.String Lists.List.
From Coq Require Import Program Arith Wf_nat NArith.
From Koika Require Import TypedSyntax Types Primitives Vect Member.
From Kalyx Require Import KalyxSource.
Open Scope string_scope.

Definition bits_const_to_nat {tau : type} (cst : type_denote tau) : nat :=
  match tau as t return type_denote t -> nat with
  | bits_t sz => fun c => Vect.Bits.to_nat c
  | _ => fun _ => 0
  end cst.

Definition fbits2_name (fn : PrimTyped.fbits2) : string :=
  match fn with
  | PrimTyped.Plus _ => "add"
  | PrimTyped.Minus _ => "sub"
  | PrimTyped.And _ => "and"
  | PrimTyped.Or _ => "or"
  | PrimTyped.Xor _ => "xor"
  | PrimTyped.EqBits _ _ => "eq"
  | PrimTyped.Lsl _ _ => "lsl"
  | PrimTyped.Lsr _ _ => "lsr"
  | PrimTyped.Compare false cLt _ => "lt"
  | PrimTyped.Compare false cLe _ => "le"
  | PrimTyped.Compare false cGt _ => "gt"
  | PrimTyped.Compare false cGe _ => "ge"
  | _ => "op"
  end.

Definition fn2_name (fn : PrimTyped.fn2) : string :=
  match fn with
  | PrimTyped.Bits2 f => fbits2_name f
  (* The typed form of the DSL's `==` is `Eq tau false` (bool-typed); the
     bits-typed `EqBits` below is only produced by Koika's own lowering. *)
  | PrimTyped.Eq _ false => "eq"
  | PrimTyped.Eq _ true => "neq"
  | _ => "op"
  end.

Definition fbits1_name (fn : PrimTyped.fbits1) : string :=
  match fn with
  | PrimTyped.Not _ => "not"
  | _ => "op"
  end.

Definition fn1_name (fn : PrimTyped.fn1) : string :=
  match fn with
  | PrimTyped.Bits1 f => fbits1_name f
  | _ => "op"
  end.

(* Which Kōika operators the lowering implements correctly.  Anything outside
   this set is desugared to [KUnsupportedE] (a loud `__UNSUPPORTED__*` marker)
   rather than silently falling back to `add` / `not`. *)

Definition fbits2_supported (fn : PrimTyped.fbits2) : bool :=
  match fn with
  | PrimTyped.Plus _ | PrimTyped.Minus _ | PrimTyped.And _ | PrimTyped.Or _
  | PrimTyped.Xor _ | PrimTyped.EqBits _ _ | PrimTyped.Lsl _ _ | PrimTyped.Lsr _ _
  | PrimTyped.Compare _ _ _ | PrimTyped.Concat _ _
  | PrimTyped.Sel _ | PrimTyped.IndexedSlice _ _ | PrimTyped.Mul _ _ | PrimTyped.Asr _ _ | PrimTyped.SliceSubst _ _ _ => true
  end.

Definition fbits2_marker (fn : PrimTyped.fbits2) : string :=
  match fn with
  | _ => "UnsupportedBinop"
  end.

Definition fn2_supported (fn : PrimTyped.fn2) : bool :=
  match fn with
  | PrimTyped.Bits2 f => fbits2_supported f
  | PrimTyped.Eq _ false => true
  | PrimTyped.Eq _ true => true
  | _ => false
  end.

Definition fn2_marker (fn : PrimTyped.fn2) : string :=
  match fn with
  | PrimTyped.Bits2 f => fbits2_marker f
  | PrimTyped.Eq _ false => "Eq"
  | PrimTyped.Eq _ true => "NotEq"
  | PrimTyped.Struct2 _ _ _ => "Struct2"
  | PrimTyped.Array2 _ _ _ => "Array2"
  end.

Definition fbits1_supported (fn : PrimTyped.fbits1) : bool :=
  match fn with
  | PrimTyped.Not _ | PrimTyped.ZExtL _ _ | PrimTyped.Slice _ _ _ | PrimTyped.SExt _ _ => true
  | _ => false
  end.

Definition fbits1_marker (fn : PrimTyped.fbits1) : string :=
  match fn with
  | PrimTyped.ZExtR _ _ => "ZExtR"
  | PrimTyped.Repeat _ _ => "Repeat"
  | PrimTyped.Lowered _ => "Lowered"
  | _ => "UnsupportedUnop"
  end.

Definition fn1_supported (fn : PrimTyped.fn1) : bool :=
  match fn with
  | PrimTyped.Bits1 f => fbits1_supported f
  | _ => false
  end.

Definition fn1_marker (fn : PrimTyped.fn1) : string :=
  match fn with
  | PrimTyped.Bits1 f => fbits1_marker f
  | PrimTyped.Display _ => "Display"
  | PrimTyped.Conv _ _ => "Conv"
  | PrimTyped.Struct1 _ _ _ => "Struct1"
  | PrimTyped.Array1 _ _ _ => "Array1"
  end.

Definition member_name {k : string * type} {sig : list (string * type)} (m : member k sig) : string :=
  match m with
  | MemberHd (name, _) _ => name
  | MemberTl (name, _) _ _ _ => name
  end.

(* slice_k e off sz : the sz bits of e at bit offset off (mask + shift). *)
Definition slice_k (e : k_expr) (off sz : nat) : k_expr :=
  KBinop "and" (KBinop "lsr" e (KConst off))
               (KBinop "sub" (KBinop "lsl" (KConst 1) (KConst sz)) (KConst 1)).

(* Structural depth of a type: a strictly-decreasing well-founded measure for
   recursion over a type's field/element sub-terms. Recurses through a
   Definition + List.map (the Kōika type_sz shape) so the guard checker
   accepts the record projections. *)
Definition struct_depth (type_depth : type -> nat) (fields : list (string * type)) : nat :=
  list_max (List.map (fun f => type_depth (snd f)) fields).

Fixpoint type_depth (tau : type) : nat :=
  match tau with
  | bits_t _ | enum_t _ => 0
  | struct_t sig => S (struct_depth type_depth sig.(struct_fields))
  | array_t sig => S (type_depth sig.(array_type))
  end.


(*! Subterm relation on types, well-founded via type_depth: the termination
    measure for unpack_split's recursion over struct/array field sub-terms. *)
Inductive type_subterm : type -> type -> Prop :=
| tst_struct_field : forall sig nm fty, In (nm, fty) sig.(struct_fields) -> type_subterm fty (struct_t sig)
| tst_array_elem : forall sig, type_subterm sig.(array_type) (array_t sig).

Lemma list_max_ge_In : forall (l : list nat) x, In x l -> x <= list_max l.
Proof.
  intros l. induction l; intros x H; simpl in *.
  - contradiction.
  - destruct H as [-> | H]; [apply Nat.le_max_l | ].
    specialize (IHl x H). apply Nat.le_trans with (m := list_max l); auto. apply Nat.le_max_r.
Defined.

Lemma type_subterm_depth : forall a b, type_subterm a b -> type_depth a < type_depth b.
Proof.
  intros a b H. induction H; simpl.
  - apply Nat.lt_succ_r. unfold struct_depth.
    apply list_max_ge_In. apply in_map_iff. exists (nm, fty). split; [reflexivity | auto].
  - apply Nat.lt_succ_r. apply Nat.le_refl.
Defined.

Lemma Acc_subterm_of_ltof : forall a, Acc (ltof type type_depth) a -> Acc type_subterm a.
Proof.
  induction 1 as [a Hrec IH].
  constructor. intros y Hy. apply IH. apply type_subterm_depth. auto.
Defined.

Lemma type_subterm_wf : well_founded type_subterm.
Proof.
  intro a. apply Acc_subterm_of_ltof. apply (well_founded_ltof type type_depth a).
Defined.

Lemma Forall_In_self : forall (l : list (string * type)), Forall (fun f => In f l) l.
Proof.
  intros l. apply Forall_forall. intros x H. exact H.
Defined.

Lemma wf_inverse_image : forall (A B : Type) (R : A -> A -> Prop) (f : B -> A),
  well_founded R -> well_founded (fun x y => R (f x) (f y)).
Proof.
  intros A B R f Hwf x.
  remember (f x) as fx. revert x Heqfx.
  induction (Hwf fx) as [fx' Hacc IH]; intros x Hx; subst.
  constructor. intros y Hy. apply (IH (f y) Hy). reflexivity.
Defined.

(*! Split a flat bit-vector back into a struct/array, mirroring Koika's
    value_of_bits.  Recurses over the type via the well-founded type_subterm
    relation, threading a Forall field-membership invariant so each field's
    slice has its type_subterm proof. *)
(*! Manually-structured well-founded recursion (a Fixpoint over the Acc of
    type_subterm) instead of Program Fixpoint, so the local split_fields/
    split_elems stay plain let-fixes and can be reasoned about directly. *)
Fixpoint unpack_split_aux (tau : type) (e : k_expr) (acc : Acc type_subterm tau) {struct acc} : k_struct :=
  match tau as t return (Acc type_subterm t -> k_struct) with
  | bits_t _ | enum_t _ => fun _ => KScalar e
  | struct_t sig => fun acc =>
      let fix split_fields (fields : list (string * type)) (H : Forall (fun f => In f sig.(struct_fields)) fields) (e : k_expr) : list k_struct :=
        match fields as f return (Forall (fun g => In g sig.(struct_fields)) f -> list k_struct) with
        | [] => fun _ => nil
        | (nm, fty) :: fields' => fun H =>
            unpack_split_aux fty (slice_k e (struct_fields_sz' type_sz fields') (type_sz fty)) (Acc_inv acc (tst_struct_field sig nm fty (Forall_inv H)))
            :: split_fields fields' (@Forall_inv_tail (string * type) (fun f => In f sig.(struct_fields)) (nm, fty) fields' H) e
        end H in
      KFields (split_fields sig.(struct_fields) (Forall_In_self sig.(struct_fields)) e)
  | array_t sig => fun acc =>
      let fix split_elems (n : nat) (e : k_expr) : list k_struct :=
        match n with
        | 0 => nil
        | S n' =>
            unpack_split_aux sig.(array_type) (slice_k e (Bits.rmul n' (type_sz sig.(array_type))) (type_sz sig.(array_type))) (Acc_inv acc (tst_array_elem sig))
            :: split_elems n' e
        end in
      KElems (split_elems sig.(array_len) e)
  end acc.

Definition unpack_split (tau : type) (e : k_expr) : k_struct :=
  unpack_split_aux tau e (type_subterm_wf tau).


(*! The split-then-recombine identity: shifting right by n then left by n
    recovers everything except the low n bits, which the mod adds back. *)
Lemma shiftl_shiftr_mod : forall a n, Nat.shiftl (Nat.shiftr a n) n + a mod 2^n = a.
Proof.
  intros a n.
  rewrite Nat.shiftr_div_pow2, Nat.shiftl_mul_pow2, Nat.mul_comm.
  symmetry. apply Nat.div_mod. apply Nat.pow_nonzero. lia.
Qed.

Section Desugar.
  Context {reg_t ext_fn_t : Type}.
  Context (R : reg_t -> type).
  Context (Sigma : ext_fn_t -> ExternalSignature).
  Context (reg_name : reg_t -> string).

  (* Flatten a struct/array value to its scalar flat bits, mirroring
     Koika's bits_of_value: field/element bits are concatenated MSB-first, so
     each field is lsl'd by the total size of the fields after it. *)
  Fixpoint pack_flatten (tau : type) (s : k_struct) {struct s} : k_expr :=
    let fix flatten_fields (fields : list (string * type)) (fs : list k_struct) {struct fs} : k_expr :=
      match fields, fs with
      | [], [] => KConst 0
      | (_, fty) :: fields', f :: fs' =>
          KBinop "add" (KBinop "lsl" (pack_flatten fty f) (KConst (struct_fields_sz' type_sz fields')))
                       (flatten_fields fields' fs')
      | _, _ => KUnsupportedE "pack"
      end in
    let fix flatten_elems (ety : type) (fs : list k_struct) {struct fs} : k_expr :=
      match fs with
      | [] => KConst 0
      | f :: fs' =>
          KBinop "add" (KBinop "lsl" (pack_flatten ety f) (KConst (Bits.rmul (List.length fs') (type_sz ety))))
                       (flatten_elems ety fs')
      end in
    match s with
    | KScalar e => match tau with bits_t _ | enum_t _ => e | _ => KUnsupportedE "pack" end
    | KFields fs => match tau with struct_t {| struct_fields := fields |} => flatten_fields fields fs | _ => KUnsupportedE "pack" end
    | KElems es => match tau with array_t {| array_type := ety |} => flatten_elems ety es | _ => KUnsupportedE "pack" end
    end.

  (* a * b as a bit-serial shift-add: sum_i (a << i) * bit_i(b), where
     bit_i(b) = lsr b i and the 0/1 select is and (a << i) (sub 0 (lsr b i)). *)
  Fixpoint mul_shift_add (a b : k_expr) (n : nat) : k_expr :=
    match n with
    | 0 => KConst 0
    | S n' => KBinop "add" (mul_shift_add a b n')
                (KBinop "and" (KBinop "lsl" a (KConst n'))
                              (KBinop "sub" (KConst 0) (KBinop "lsr" b (KConst n'))))
    end.

  Fixpoint desugar_expr {sig : tsig string} {tau : type}
      (a : @action unit string string reg_t ext_fn_t R Sigma sig tau) : k_expr :=
    match a with
    | Const cst => KConst (bits_const_to_nat cst)
    | Var m => KVar (member_name m)
    | Read _port idx => KRead (reg_name idx)
    | Binop (PrimTyped.Bits2 (PrimTyped.Concat _ sz2)) a1 a2 =>
        KBinop "add" (KBinop "lsl" (desugar_expr a1) (KConst sz2)) (desugar_expr a2)
    | Binop (PrimTyped.Bits2 (PrimTyped.Mul _ sz2)) a1 a2 =>
        mul_shift_add (desugar_expr a1) (desugar_expr a2) sz2
    | Binop (PrimTyped.Bits2 (PrimTyped.Compare true c sz)) a1 a2 =>
        let bias := KBinop "lsl" (KConst 1) (KConst (sz - 1)) in
        let l := KBinop "xor" (desugar_expr a1) bias in
        let r := KBinop "xor" (desugar_expr a2) bias in
        match c with
        | cLt => KBinop "lt" l r
        | cLe => KBinop "le" l r
        | cGt => KBinop "gt" l r
        | cGe => KBinop "ge" l r
        end
    | Binop (PrimTyped.Bits2 (PrimTyped.Asr sz _)) a1 a2 =>
        KBinop "add" (KBinop "lsr" (desugar_expr a1) (desugar_expr a2))
          (KBinop "and" (KBinop "sub" (KConst 0) (KBinop "lsr" (desugar_expr a1) (KConst (sz - 1))))
                        (KBinop "lsl" (KBinop "sub" (KBinop "lsl" (KConst 1) (desugar_expr a2)) (KConst 1))
                                      (KBinop "sub" (KConst sz) (desugar_expr a2))))
    | Binop (PrimTyped.Bits2 (PrimTyped.SliceSubst _ offset width)) a1 a2 =>
        KBinop "or" (KBinop "and" (desugar_expr a1)
                       (KUnop "not" (KBinop "lsl" (KBinop "sub" (KBinop "lsl" (KConst 1) (KConst width)) (KConst 1)) (KConst offset))))
                    (KBinop "lsl" (desugar_expr a2) (KConst offset))
    | Binop (PrimTyped.Bits2 (PrimTyped.Sel _)) a1 a2 =>
        KBinop "and" (KBinop "lsr" (desugar_expr a1) (desugar_expr a2)) (KConst 1)
    | Binop (PrimTyped.Bits2 (PrimTyped.IndexedSlice _ width)) a1 a2 =>
        KBinop "and" (KBinop "lsr" (desugar_expr a1) (desugar_expr a2)) (KConst (Nat.pow 2 width - 1))
    | Binop fn a1 a2 =>
        if fn2_supported fn
        then KBinop (fn2_name fn) (desugar_expr a1) (desugar_expr a2)
        else KUnsupportedE (fn2_marker fn)
    | Unop (PrimTyped.Bits1 (PrimTyped.ZExtL _ _)) a1 =>
        desugar_expr a1
    | Unop (PrimTyped.Bits1 (PrimTyped.SExt sz _)) a1 =>
        KBinop "sub" (desugar_expr a1)
          (KBinop "lsl" (KBinop "lsr" (desugar_expr a1) (KConst (sz - 1))) (KConst sz))
    | Unop (PrimTyped.Bits1 (PrimTyped.Slice _ offset width)) a1 =>
        KBinop "and" (KBinop "lsr" (desugar_expr a1) (KConst offset)) (KConst (Nat.pow 2 width - 1))
    | Unop (PrimTyped.Conv _ PrimTyped.Pack) (Unop (PrimTyped.Conv _ PrimTyped.Unpack) v) =>
        desugar_expr v
    | Unop (PrimTyped.Conv tau PrimTyped.Pack) a1 =>
        match a1 with
        | Const cst => KConst (Vect.Bits.to_nat (bits_of_value cst))
        | _ => match tau with
               | bits_t _ => desugar_expr a1
               | _ => KUnsupportedE "pack_runtime_struct"
               end
        end
    | Unop (PrimTyped.Conv tau PrimTyped.Unpack) a1 =>
        match tau with
        | bits_t _ => desugar_expr a1
        | _ => KUnsupportedE "unpack_struct"
        end
    | Unop (PrimTyped.Conv _ PrimTyped.Ignore) _ =>
        KConst 0
    | Unop fn a1 =>
        if fn1_supported fn
        then KUnop (fn1_name fn) (desugar_expr a1)
        else KUnsupportedE (fn1_marker fn)
    | APos _ a => desugar_expr a
    | _ => KUnsupportedE "Fail/Bind/ExternalCall/InternalCall"
    end.

  Fixpoint desugar_action {sig : tsig string} {tau : type}
      (a : @action unit string string reg_t ext_fn_t R Sigma sig tau) : k_action :=
    match a with
    | Write _port idx value => KWrite (reg_name idx) (desugar_expr value)
    | Assign m value => KAssign (member_name m) (desugar_expr value)
    | Seq a1 a2 => KSeq (desugar_action a1) (desugar_action a2)
    | If cond tb fb => KIf (desugar_expr cond) (desugar_action tb) (desugar_action fb)
    | APos _ a => desugar_action a
    | Fail _ => KUnsupported "Fail"
    | _ => KUnsupported "Bind/ExternalCall/InternalCall"
    end.

  (* Recursive struct/array desugar: maps a struct/array-typed action to a
     k_struct.  A constant struct folds through bits_of_value + unpack_split;
     unpack splits its flat argument; everything else is scalar. *)
  Fixpoint desugar_struct {sig : tsig string} {tau : type}
      (a : @action unit string string reg_t ext_fn_t R Sigma sig tau) : k_struct :=
    match a with
    | Const cst => unpack_split tau (KConst (Vect.Bits.to_nat (bits_of_value cst)))
    | Unop (PrimTyped.Conv tau' PrimTyped.Unpack) a1 => unpack_split tau' (desugar_expr a1)
    | APos _ a => desugar_struct a
    | _ => KScalar (desugar_expr a)
    end.
End Desugar.

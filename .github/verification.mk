# Audit the SIMD-0376 entry and its callees in the same linked image.
routines := pow2 double4 cached-add scalar
linked_checks := $(addsuffix -conformance,$(routines))
timed = /usr/bin/time -f '$@ elapsed %E'
export XED_KIT := $(RUNNER_TEMP)/xed-kit

.PHONY: prepare-chunk prepare-chunk-mutations signature-scalar signature-scalar-mutations key-table key-table-mutations zip215 zip215-mutations decompress-r decompress-r-mutations full-ladder stage-round stage-round-mutations radix16 radix16-mutations verify certificates ladder-mutations ladder torsion torsion-mutations pow2-z3 xed-kit fixed-conformance \
        $(routines) $(linked_checks) cached-add-mutations scalar-mutations

.PHONY: policy-flow-conformance

verify: policy-flow-conformance verify-batch-mutations sha512-challenge-mutations prepare-chunk-mutations signature-scalar-mutations key-table-mutations zip215-mutations decompress-r-mutations full-ladder stage-round-mutations radix16-mutations ladder-mutations certificates cached-add-mutations $(linked_checks) \
        scalar-mutations torsion-mutations fixed-conformance pow2-z3

# Pure hash specification, known answers and single-lane refinement.
.PHONY: sha512-spec
sha512_work := $(RUNNER_TEMP)/sha512-proof
sha512-spec:
	mkdir -p "$(sha512_work)"
	cp -R verification/sha512 verification/crate/sha512_challenge/coq "$(sha512_work)/"
	cd "$(sha512_work)" && coq_makefile -Q sha512 SHA512 sha512/*.v \
	  -Q coq Ed25519Simd.Sha512Challenge -Q "$(ED25519_SIMD_COQ_LIBRARIES)/machine" Machine \
	  coq/Output.v -o Makefile
	$(MAKE) -C "$(sha512_work)"

.PHONY: sha512-challenge sha512-challenge-mutations
sha512-challenge:
	$(timed) python3 -B verification/crate/sha512_challenge/audit.py "$(RELEASE_ELF)" \
	  --output "$(RUNNER_TEMP)/sha512-challenge-audit" $(if $(filter all,$(MACHINE_BACKEND)),--native)

sha512-challenge-mutations: sha512-challenge
	$(timed) python3 -B verification/crate/sha512_challenge/mutations.py "$(RELEASE_ELF)" \
	  --audit "$(RUNNER_TEMP)/sha512-challenge-audit"

certificates:
	$(timed) cargo build --locked --release \
	  --features verify-asm-pow2,verify-asm-double4,verify-asm-cached-add,verify-asm-scalar \
	  --lib --target x86_64-unknown-linux-gnu

pow2-z3:
	$(timed) /usr/bin/python3 -B verification/crate/pow2/check.py "$(RELEASE_ELF)"

audit_driver := audit.py
pow2: audit_driver := coq_proof.py
$(routines):
	$(timed) /usr/bin/python3 -B verification/crate/$(subst -,_,$@)/$(audit_driver) "$(RELEASE_ELF)" \
	  --output "$(RUNNER_TEMP)/$@-audit" --cases "$(RUNNER_TEMP)/$@-cases.jsonl" --seed 42

ladder:
	$(timed) /usr/bin/python3 -B verification/crate/ladder_step/audit.py "$(RELEASE_ELF)" \
	  --output "$(RUNNER_TEMP)/ladder-step-audit"

ladder-mutations: full-ladder
	$(timed) /usr/bin/python3 -B verification/crate/ladder_step/mutations.py "$(RELEASE_ELF)" \
	  --audit "$(RUNNER_TEMP)/full-ladder-audit"

torsion:
	$(timed) python3 -B verification/crate/torsion/audit.py "$(RELEASE_ELF)" \
	  --output "$(RUNNER_TEMP)/torsion-audit"

torsion-mutations: torsion
	$(timed) python3 -B verification/crate/torsion/mutations.py "$(RELEASE_ELF)" \
	  --audit "$(RUNNER_TEMP)/torsion-audit"

cached-add-mutations scalar-mutations: %-mutations:
	$(timed) python3 -B verification/crate/$(subst -,_,$*)/mutations.py \
	  --output "$(RUNNER_TEMP)/$@" $(if $(filter all,$(MACHINE_BACKEND)),--native)

xed-kit:
	$(timed) verification/machine/tests/xed/build-kit.sh "$(XED_KIT)"

fixed-conformance: xed-kit
	$(timed) python3 -B verification/machine/tests/run.py --backend "$(MACHINE_BACKEND)" \
	  --report "$(RUNNER_TEMP)/fixed-report.json" --failure "$(RUNNER_TEMP)/fixed-failure.json"

$(linked_checks): %-conformance: % xed-kit
	$(timed) python3 -B verification/machine/tests/run.py --backend "$(MACHINE_BACKEND)" --cases "$(RUNNER_TEMP)/$*-cases.jsonl" \
	  --report "$(RUNNER_TEMP)/$*-report.json" --failure "$(RUNNER_TEMP)/$*-failure.json"

radix16:
	$(timed) python3 -B verification/crate/radix16/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/radix16-audit"

radix16-mutations: radix16
	$(timed) python3 -B verification/crate/radix16/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/radix16-audit"

stage-round:
	$(timed) python3 -B verification/crate/stage_round/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/stage-round-audit"

stage-round-mutations: full-ladder
	$(timed) python3 -B verification/crate/stage_round/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/full-ladder-audit"

full-ladder:
	$(timed) python3 -B verification/crate/full_ladder/audit.py "$(RELEASE_ELF)" \
	  --output "$(RUNNER_TEMP)/full-ladder-audit"

key-table: full-ladder
	$(timed) python3 -B verification/crate/key_table/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/key-table-audit" --dependencies "$(RUNNER_TEMP)"

key-table-mutations: key-table
	$(timed) python3 -B verification/crate/key_table/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/key-table-audit"

decompress-r:
	$(timed) python3 -B verification/crate/decompress_r/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/decompress-r-audit"

decompress-r-mutations: decompress-r
	$(timed) python3 -B verification/crate/decompress_r/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/decompress-r-audit"

zip215: full-ladder radix16 torsion decompress-r
	$(timed) python3 -B verification/crate/zip215/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/zip215-audit" --dependencies "$(RUNNER_TEMP)"

zip215-mutations: zip215
	$(timed) python3 -B verification/crate/zip215/mutations.py "$(RELEASE_ELF)" --audit "$(RUNNER_TEMP)/zip215-audit"

signature-scalar:
	$(timed) python3 -B verification/crate/signature_scalar/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/signature-scalar-audit"

signature-scalar-mutations: signature-scalar
	$(timed) python3 -B verification/crate/signature_scalar/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/signature-scalar-audit"

prepare-chunk: zip215 key-table signature-scalar
	$(timed) python3 -B verification/crate/prepare_chunk/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/prepare-chunk-audit" --dependencies "$(RUNNER_TEMP)"

prepare-chunk-mutations: prepare-chunk
	$(timed) python3 -B verification/crate/prepare_chunk/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/prepare-chunk-audit"

.PHONY: verify-batch verify-batch-mutations
verify-batch: sha512-challenge prepare-chunk zip215
	$(timed) python3 -B verification/crate/verify_batch/audit.py "$(RELEASE_ELF)" \
		--output "$(RUNNER_TEMP)/verify-batch-audit" --dependencies "$(RUNNER_TEMP)"

policy-flow-conformance: verify-batch xed-kit
	$(timed) python3 -B verification/machine/tests/xed/policy_flow.py \
	  --audit "$(RUNNER_TEMP)/verify-batch-audit" --xed-kit "$(XED_KIT)"

verify-batch-mutations: verify-batch
	$(timed) python3 -B verification/crate/verify_batch/mutations.py "$(RELEASE_ELF)" \
		--audit "$(RUNNER_TEMP)/verify-batch-audit"

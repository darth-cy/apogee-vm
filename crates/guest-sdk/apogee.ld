/* The guest memory map, which `docs/spec/ecall-abi.md` §5 documents, symbols
   included.

   The symbol names __bss_start, __bss_end, __heap_start and __stack_top are
   referenced by name: crt0 in src/lib.rs zeroes the first range and the bump
   allocator lives between the last two.

   Every writable byte the guest can touch is declared as one loadable segment
   that runs to the top of RAM. The zkVM executor does not need that -- it makes
   the whole of RAM addressable by construction -- but an image whose stack
   and heap are in no PT_LOAD is an image whose program headers are a lie about
   its own memory, and any loader that believes them leaves the first push
   pointing at nothing. The headers say what the image needs, whoever reads
   them; the reservation is NOBITS, so the file does not grow.
   crates/loader/tests/layout.rs reads the headers and pins this. */
MEMORY { RAM (rwx) : ORIGIN = 0x00010000, LENGTH = 0x7FFF0000 }
ENTRY(_start)
SECTIONS {
  /* Every segment starts on its own page. A loader that maps each PT_LOAD
     independently maps the page containing p_vaddr, so two segments sharing a
     page means the second mapping's permissions win for the whole page: an
     unaligned .rodata would strip execute from the tail of .text, and an
     unaligned .bss would put zero-fill on a read-only page, which is refused
     outright. The zkVM executor is indifferent -- it has no pages -- so this
     costs three pages of address space to keep one ELF running under both. */
  .text   : ALIGN(4096) { *(.text._start) *(.text*) } > RAM
  .rodata : ALIGN(4096) {
    *(.rodata*)
    /* Unwind tables, which the toolchain's core, alloc and compiler_builtins
       carry though a guest never unwinds. Unlisted, they are an orphan, and
       once --gc-sections leaves .rodata empty the linker puts that orphan
       straight after .text, a read-only segment on .text's page. */
    *(.eh_frame_hdr)
    *(.eh_frame)
    *(.gcc_except_table*)
  } > RAM
  /* The delegation declarations (docs/spec/precompiles.md §1): one u32 per
     precompile shim the guest links, its ecall number, each an input section
     of its own that --gc-sections keeps exactly where the shim is. An output
     section of their own, which the loader reads by name and nothing else
     declares; empty, it is dropped. Never on .text's last page: when
     --gc-sections leaves .rodata empty, the address skips to the next page. */
  .apogee.delegations MAX(ALIGN(4), ALIGN(ADDR(.text) + SIZEOF(.text), 4096)) : {
    *(.apogee.delegations.*)
  } > RAM
  .data   : ALIGN(4096) { *(.data*) } > RAM
  .bss    : ALIGN(4096) {
    __bss_start = .;
    *(.bss*)
    *(COMMON)
    __bss_end = .;
    . = ALIGN(16);
    __heap_start = .;
    /* The heap grows up from here and the stack down from __stack_top; the
       reservation between them is what makes both addressable. crt0 zeroes
       only __bss_start..__bss_end, so this costs no startup cycles. */
    . = ORIGIN(RAM) + LENGTH(RAM);
  } > RAM
  __stack_top = ORIGIN(RAM) + LENGTH(RAM);
  /* The RX programs (docs/spec/rx.md §3.1): the one input section
     guest_sdk::rx_programs! writes, kept whole though nothing references
     it, and INFO, not allocated: in no segment, so no op word is in RAM, and
     read by the loader by name. Empty, it is dropped. */
  .apogee.rx (INFO) : {
    KEEP(*(.apogee.rx))
  }
}

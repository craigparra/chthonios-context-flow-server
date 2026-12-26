package flows.demo.runtime;

/** A case of a union. `tag` is the case's name in the flow language, which JSON holds it by. */
public interface Case {
    String tag();
}
